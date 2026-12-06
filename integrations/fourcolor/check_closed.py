"""Compile Alon 7.5 and the pinned four-colour proof in a single Lean environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = "3db71e0a786a1f19be04c5266fe3d06fed216885"
NAMES = ("AlonTarsi", "CycleTriangleColoring", "CubicEdgeColoring", "PlanarColorSigns", "PlaneFourColorBridge")
PROJECT_MODULES = [Path("MathPapers/Combinatorics", name + ".lean") for name in NAMES]
PROJECT_MODULES += [Path("MathPapers/Examples", name + ".lean")
                    for name in ("PlanarColorSigns", "PlaneFourColorDomain")]
INTEGRATION = Path("integrations/fourcolor")
ADAPTER = INTEGRATION / "FromUpstream.lean"
MODULE = Path("MathPapers/Integrations/FourColor.lean")
AUDIT = INTEGRATION / "CheckClosed.lean"
REDUCTION_AUDIT = INTEGRATION / "CheckReduction.lean"
PATCH = INTEGRATION / "lean-4.34.patch"
TOOL = INTEGRATION / "check_closed.py"
ENDPOINT = "MathPapers.Integrations.FourColor.corollary_7_5"


def digests(directory, paths):
    return {str(p): hashlib.sha256((directory / p).read_bytes()).hexdigest() for p in paths}



def materialize(directory):
    for path in [*PROJECT_MODULES, ADAPTER]:
        target = directory / (MODULE if path == ADAPTER else path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((ROOT / path).read_bytes())
    subprocess.run(["git", "apply", "--no-index", str(ROOT / PATCH)],
                   cwd=directory, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["cache-bridge", "cache-complete", "bridge", "complete"])
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--report", type=Path, help="write evidence from a successful complete check")
    parser.add_argument("--client", type=Path, help="check a client importing MathPapers.Integrations.FourColor")
    args = parser.parse_args()
    if (args.report or args.client) and args.stage != "complete":
        parser.error("--report and --client require the complete check")
    upstream = args.upstream.resolve()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True).strip()
    if rev != REVISION:
        raise SystemExit(f"Expected upstream {REVISION}, found {rev}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=upstream, check=True)
    with tempfile.TemporaryDirectory(prefix="alon-joint-") as temp:
        compiled = Path(temp)
        materialize(compiled)
        if args.stage.startswith("cache-"):
            sources = [compiled / p for p in PROJECT_MODULES]
            if args.stage == "cache-complete":
                sources.extend((upstream / "FourColor").rglob("*.lean"))
            imports = {word for path in sources for line in path.read_text().splitlines()
                       if line.startswith("import ") for word in line.split()[1:]
                       if word == "Mathlib" or word.startswith("Mathlib.")}
            subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=upstream, check=True)
            return
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=upstream, text=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(compiled), search.strip()]))
        sources = list(PROJECT_MODULES)
        if args.stage == "complete":
            sources.append(MODULE)
        for path in sources:
            out = compiled / path.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            source = compiled / path
            print(f"Checking {path}", flush=True)
            subprocess.run(["lean", "-R", str(compiled), "-o", str(out), str(source)],
                           cwd=upstream, env=env, check=True)
        def check_audit(path):
            result = subprocess.run(["lean", "-R", str(ROOT), str(ROOT / path)], cwd=upstream,
                                    env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        reduction_log = check_audit(REDUCTION_AUDIT)
        if args.stage == "complete":
            audit_log = reduction_log + check_audit(AUDIT)
            if args.client:
                subprocess.run(["lean", str(args.client.resolve())], cwd=upstream, env=env, check=True)
            if args.report:
                manifest = json.loads((upstream / "lake-manifest.json").read_text())
                report = {
                    "status": "kernel_checked", "declaration": ENDPOINT,
                    "project_commit": subprocess.check_output(
                        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                    "upstream_commit": REVISION,
                    "toolchain": (upstream / "lean-toolchain").read_text().strip(),
                    "lean_version": subprocess.check_output(["lean", "--version"], cwd=upstream, text=True).strip(),
                    "mathlib_commit": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
                    "source_sha256": digests(ROOT, [*PROJECT_MODULES, ADAPTER, AUDIT, REDUCTION_AUDIT, PATCH, TOOL]),
                    "compiled_source_sha256": digests(compiled, sources),
                    "audit_output": audit_log.splitlines(),
                }
                if run_id := os.environ.get("GITHUB_RUN_ID"):
                    report["actions_run"] = (f"https://github.com/{os.environ['GITHUB_REPOSITORY']}"
                                             f"/actions/runs/{run_id}/attempts/{os.environ['GITHUB_RUN_ATTEMPT']}")
                args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
