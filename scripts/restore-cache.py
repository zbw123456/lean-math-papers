#!/usr/bin/env python3
"""Restore the verified private GitHub cache snapshot, without overwriting caches."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path, PurePosixPath


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def verify_archive(archive, manifest):
    entries = {entry["path"]: entry for entry in manifest["files"]}
    require(len(entries) == manifest["file_count"], "Duplicate manifest paths")
    roots = manifest["roots"]
    for root in roots:
        require(root in (".lake/build", ".tools/mathlib-cache") or
                re.fullmatch(r"\.lake/packages/[A-Za-z0-9_-]+/\.lake", root),
                f"Unexpected cache root: {root}")
    for name in entries:
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and
                str(path) == name and any(name.startswith(root + "/") for root in roots),
                f"Unsafe cache path: {name}")
    seen = set()
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            require(member.isfile() and member.name in entries and member.name not in seen,
                    f"Unexpected archive member: {member.name}")
            entry = entries[member.name]
            require(member.size == entry["size"], f"Size mismatch: {member.name}")
            digest = hashlib.sha256()
            stream = tar.extractfile(member)
            require(stream is not None, f"Unreadable member: {member.name}")
            with stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(chunk)
            require(digest.hexdigest() == entry["sha256"], f"Hash mismatch: {member.name}")
            seen.add(member.name)
    require(seen == set(entries), "Archive is missing files")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path.cwd())
    parser.add_argument("--descriptor", type=Path,
                        default=Path(__file__).resolve().parents[1] / "reports/cache-backup.json")
    parser.add_argument("--archive", type=Path, help="Use a local archive instead of downloading")
    parser.add_argument("--manifest", type=Path, help="Manifest accompanying --archive")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    require(bool(args.archive) == bool(args.manifest), "Provide both --archive and --manifest")
    project = args.project.resolve()
    descriptor = json.loads(args.descriptor.read_text())
    require(descriptor["schema_version"] == 1, "Unsupported backup descriptor")
    assets = descriptor["assets"]
    require(len(assets) == 2, "Expected archive and manifest")
    for asset in assets:
        require(Path(asset["name"]).name == asset["name"], "Unsafe asset name")
    with tempfile.TemporaryDirectory(prefix="lean-cache-restore-") as temporary:
        work = Path(temporary)
        if args.archive:
            archive, manifest_path = args.archive, args.manifest
        else:
            print("Downloading the private GitHub cache snapshot…", flush=True)
            subprocess.run(["gh", "release", "download", descriptor["release_tag"],
                            "--repo", descriptor["repository"], "--dir", str(work),
                            "--pattern", assets[0]["name"], "--pattern", assets[1]["name"]],
                           check=True)
            archive, manifest_path = (work / asset["name"] for asset in assets)
        for path, asset in zip((archive, manifest_path), assets):
            require(path.stat().st_size == asset["size"] and sha256(path) == asset["sha256"],
                    f"Release asset does not match the trusted descriptor: {path.name}")
        manifest = json.loads(manifest_path.read_text())
        require(manifest["schema_version"] == 1, "Unsupported manifest")
        require(manifest["platform"] == {"system": platform.system(), "machine": platform.machine()},
                "This snapshot requires the original platform (macOS Apple Silicon)")
        for name, expected in manifest["source_sha256"].items():
            path = project / name
            require(path.is_file() and sha256(path) == expected,
                    f"Missing or changed source/configuration: {name}; rebuild the cache instead")
        for name, expected in manifest["dependency_revisions"].items():
            path = project / ".lake/packages" / name
            actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"],
                                             text=True).strip()
            require(actual == expected, f"Dependency revision mismatch: {name}")
            require(not subprocess.check_output(["git", "-C", str(path), "status", "--porcelain"],
                                                text=True), f"Modified dependency source: {name}")
        entries = verify_archive(archive, manifest)
        print(f"Verified {len(entries):,} cache files and all source/version hashes.", flush=True)
        if args.verify_only:
            return
        roots = manifest["roots"]
        for name in roots:
            target = project / name
            require(not target.exists() and not target.is_symlink(),
                    f"Cache already exists; refusing to overwrite: {name}")
            require(target.resolve().is_relative_to(project), f"Cache escapes project: {name}")
        require(shutil.disk_usage(project).free > manifest["logical_bytes"] + 128 * 1024**2,
                "Insufficient free disk space for the uncompressed cache")
        (project / ".tools").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="cache-restore-", dir=project / ".tools") as staging:
            stage = Path(staging)
            with tarfile.open(archive, "r:gz") as tar:
                for member in tar:
                    target = stage / member.name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with tar.extractfile(member) as source, target.open("xb") as output:
                        shutil.copyfileobj(source, output)
                    entry = entries[member.name]
                    target.chmod(entry["mode"] & 0o777)
                    os.utime(target, ns=(entry["mtime_ns"], entry["mtime_ns"]))
            for name in roots:
                target = project / name
                require(not target.exists() and not target.is_symlink(), f"Cache appeared: {name}")
                target.parent.mkdir(parents=True, exist_ok=True)
                os.replace(stage / name, target)
        print("Cache restored. Run python3 scripts/verify.py to check the project.")


if __name__ == "__main__":
    main()
