"""Serially build the Lean sources for both order-seven finite certificates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

from replay_bkw_four_certificate import process_tree


ROOT = Path(__file__).resolve().parents[1]
PLAN = "scripts/bkw_six_replay.json"
PACKAGE = "MathPapers.Combinatorics."
TARGETS = ("BKWLatinClassify", "BKWLatinSevenValue")
MODULE = re.compile(r"BKWLatin[A-Za-z0-9_]+")
IMPORT_LINE = re.compile(r"^import[ \t]+([^\n]+)", re.M)


def source_path(module):
    return "MathPapers/Combinatorics/" + module + ".lean"


def local_dependencies(data):
    names = []
    for line in IMPORT_LINE.findall(data.decode()):
        for full in line.partition("--")[0].split():
            if not full.startswith("MathPapers."):
                continue
            if not full.startswith(PACKAGE) or not MODULE.fullmatch(full[len(PACKAGE):]):
                raise ValueError(f"Undeclared six-square certificate prerequisite: {full}")
            names.append(full[len(PACKAGE):])
    return names


def checked_plan(root, reviewed=None):
    """Check source hashes, dependency order, reachability and the manifest hash."""
    raw = (root / PLAN).read_bytes()
    plan_hash = hashlib.sha256(raw).hexdigest()
    if reviewed is not None and reviewed.get(PLAN) != plan_hash:
        raise ValueError(f"{PLAN} differs from the verification inputs")
    plan = json.loads(raw)
    if plan.get("schema_version") != 1 or tuple(plan.get("targets", [])) != TARGETS:
        raise ValueError("Unexpected six-square replay manifest header")
    seen = {}
    seen_deps = {}
    for entry in plan["sources"]:
        name = entry["module"]
        if not MODULE.fullmatch(name) or name in seen:
            raise ValueError(f"Invalid or duplicate six-square module {name!r}")
        path = source_path(name)
        data = (root / path).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if digest != entry["sha256"] or (reviewed is not None and reviewed.get(path) != digest):
            raise ValueError(f"Unverified six-square source {path}")
        deps = set(local_dependencies(data))
        if deps - seen.keys():
            raise ValueError(f"Out-of-order six-square imports at {name}: {sorted(deps - seen.keys())}")
        seen[name] = digest
        seen_deps[name] = deps
    if set(TARGETS) - seen.keys():
        raise ValueError("Missing six-square replay target")
    reachable = set()
    todo = list(TARGETS)
    while todo:
        current = todo.pop()
        if current not in reachable:
            reachable.add(current)
            todo.extend(seen_deps[current])
    if set(seen) != reachable:
        raise ValueError("Six-square manifest includes sources outside the two certificates")
    return plan_hash, list(seen)


def run_module(name, fresh, ceiling, root):
    env = {**os.environ, "LEAN_NUM_THREADS":"1"}
    lake = ["bash", "scripts/lake.sh"]
    cmd = (lake + ["env","lean","-j1","-DwarningAsError=true",source_path(name)]
           if fresh else lake + ["build",PACKAGE+name])
    started = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=root, env=env, start_new_session=True)
    peak = 0
    try:
        while proc.poll() is None:
            peak = max(peak, *process_tree(proc.pid))
            if ceiling is not None and peak > ceiling:
                raise RuntimeError(f"{name} exceeded the requested sampled per-process RSS limit")
            time.sleep(0.15)
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode, cmd)
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
            proc.wait()
    print(f"K6_MODULE_OK {name} mode={'fresh' if fresh else 'lake'} "
          f"wall_seconds={time.monotonic()-started:.2f} sampled_peak_MiB={peak/1024**2:.1f}",flush=True)
    return peak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh",action="store_true",help="also kernel-recheck every listed source")
    parser.add_argument("--rss-limit-mib",type=int,default=os.environ.get("BKW_SIX_RSS_LIMIT_MIB"),
                        help="optional per-process sampled RSS ceiling in MiB")
    args = parser.parse_args()
    if args.rss_limit_mib is not None and args.rss_limit_mib <= 0:
        parser.error("--rss-limit-mib must be positive")
    ceiling = args.rss_limit_mib * 1024**2 if args.rss_limit_mib is not None else None
    plan_hash, names = checked_plan(ROOT)
    start = time.monotonic()
    peak = 0
    for name in names:
        peak = max(peak,run_module(name,False,ceiling,ROOT))
    if args.fresh:
        for name in names:
            peak = max(peak,run_module(name,True,ceiling,ROOT))
    if (plan_hash,names) != checked_plan(ROOT):
        raise RuntimeError("Six-square replay inputs changed during verification")
    print(f"K6_CERTIFICATES_OK {plan_hash} modules={len(names)} "
          f"mode={'fresh' if args.fresh else 'lake'} wall_seconds={time.monotonic()-start:.2f} "
          f"sampled_peak_MiB={peak/1024**2:.1f}")


if __name__ == "__main__":
    main()
