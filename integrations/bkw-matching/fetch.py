"""Fetch the transitive Lean source imports for the pinned matching decision routine."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import sys
import time
from urllib.request import urlopen

REVISION = "231fff3d84657fd4e36282e32c099d048bbe6b68"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
BASE = f"https://raw.githubusercontent.com/openai/math/{REVISION}/lean/"
ROOT = "OAI.Computability.MatchingCount.BinarySolve"


def fetch(module):
    path = Path(*module.split(".")).with_suffix(".lean")
    for attempt in range(4):
        try:
            with urlopen(BASE + path.as_posix(), timeout=45) as response:
                source = response.read()
            break
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)
    return path, source


def main():
    directory = Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    pending = {ROOT}
    hashes = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        while pending:
            following = set()
            for module, (path, data) in zip(sorted(pending), pool.map(fetch, sorted(pending))):
                target = directory / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                hashes[module] = hashlib.sha256(data).hexdigest()
                for line in data.decode().splitlines():
                    match = re.match(r"^(?:(?:public|private|meta) )*import\s+(.+)", line)
                    if match:
                        following.update(m for m in match[1].split() if m.startswith("OAI."))
            pending = following - hashes.keys()
    (directory / "source-hashes.json").write_text(json.dumps(hashes, indent=2, sort_keys=True))
    (directory / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    (directory / "lakefile.toml").write_text(
        'name = "BKWMatching"\nversion = "0.1.0"\n\n[leanOptions]\nautoImplicit = false\n'
        '\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\n'
        f'rev = "{MATHLIB}"\n\n[[lean_lib]]\nname = "OAI"\n')
    print(f"Fetched {len(hashes)} pinned proof modules.", flush=True)


if __name__ == "__main__":
    main()
