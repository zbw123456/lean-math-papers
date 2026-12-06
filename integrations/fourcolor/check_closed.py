"""Compile Alon 7.5 and the pinned four-colour proof in a single Lean environment."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = "3db71e0a786a1f19be04c5266fe3d06fed216885"
NAMES = ("AlonTarsi", "CycleTriangleColoring", "CubicEdgeColoring", "PlanarColorSigns", "PlaneFourColorBridge")
BRIDGE = [Path("MathPapers/Combinatorics", name + ".lean") for name in NAMES]
ADAPTER = Path("integrations/fourcolor/FromUpstream.lean")


# SimpleGraph.Path in mathlib 4.19 was split into the Connectivity modules.
OLD_PATH = "import Mathlib.Combinatorics.SimpleGraph.Path\n"
NEW_PATH = "import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected\n"


def joint_source(path):
    text = path.read_text()
    if path == ROOT / BRIDGE[-1]:
        if text.count(OLD_PATH) != 1:
            raise ValueError(f"Review the mathlib path import in {path}")
        text = text.replace(OLD_PATH, NEW_PATH)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["cache-bridge", "cache-complete", "bridge", "complete"])
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    upstream = args.upstream.resolve()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True).strip()
    if rev != REVISION:
        raise SystemExit(f"Expected upstream {REVISION}, found {rev}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=upstream, check=True)
    if args.stage.startswith("cache-"):
        sources = [ROOT / p for p in BRIDGE]
        if args.stage == "cache-complete":
            sources.extend((upstream / "FourColor").rglob("*.lean"))
        imports = {word for path in sources for line in joint_source(path).splitlines()
                   if line.startswith("import ") for word in line.split()[1:]
                   if word == "Mathlib" or word.startswith("Mathlib.")}
        # Compile diagnostics should identify any moved import explicitly.
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=upstream, check=True)
        return
    with tempfile.TemporaryDirectory(prefix="alon-joint-") as temp:
        compiled = Path(temp)
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=upstream, text=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(compiled), search.strip()]))
        sources = list(BRIDGE)
        if args.stage == "complete":
            sources.append(ADAPTER)
        for path in sources:
            out = compiled / path.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            source = compiled / path
            source.write_text(joint_source(ROOT / path))
            print(f"Checking {path}", flush=True)
            subprocess.run(["lean", "-R", str(compiled), "-o", str(out), str(source)],
                           cwd=upstream, env=env, check=True)
        if args.stage == "complete":
            subprocess.run(["lean", "-R", str(ROOT), str(ROOT / "integrations/fourcolor/CheckClosed.lean")],
                           cwd=upstream, env=env, check=True)


if __name__ == "__main__":
    main()
