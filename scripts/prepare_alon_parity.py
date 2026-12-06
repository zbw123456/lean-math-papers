"""Materialize the pinned, source-only Erdős 842 parity dependency for Lean 4.19."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "papers" / "alon-1999-parity-port.json"
OUTPUT = ROOT / ".lake" / "alon-parity" / "ErdosProblems" / "Erdos842"
CACHE = ROOT / ".tools" / "alon-parity-sources"


def checked_write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
    os.replace(f.name, path)


def prepare():
    manifest = json.loads(MANIFEST.read_text())
    base_url = ("https://raw.githubusercontent.com/plby/lean-proofs/" +
                manifest["commit"] + "/src/latest/ErdosProblems/Erdos842/")

    def materialize(entry):
        name = entry["module"] + ".lean"
        target = OUTPUT / name
        if target.exists() and sha256(target.read_bytes()).hexdigest() == entry["ported_sha256"]:
            return target
        source = CACHE / name
        if source.exists() and sha256(source.read_bytes()).hexdigest() == entry["upstream_sha256"]:
            data = source.read_bytes()
        else:
            with urlopen(base_url + name, timeout=45) as response:
                data = response.read(512 * 1024)
            if sha256(data).hexdigest() != entry["upstream_sha256"]:
                raise ValueError(f"Upstream SHA-256 mismatch for {name}")
            checked_write(source, data)
        lines = data.decode().splitlines(keepends=True)
        # Apply replacements from the end, keeping original line coordinates stable.
        for start, end, replacement in reversed(entry["line_edits"]):
            lines[start:end] = replacement.splitlines(keepends=True)
        ported = "".join(lines).encode()
        if sha256(ported).hexdigest() != entry["ported_sha256"]:
            raise ValueError(f"Lean 4.19 port SHA-256 mismatch for {name}")
        checked_write(target, ported)
        return target

    with ThreadPoolExecutor(max_workers=4) as pool:
        paths = list(pool.map(materialize, manifest["files"]))
    return paths


if __name__ == "__main__":
    prepare()
