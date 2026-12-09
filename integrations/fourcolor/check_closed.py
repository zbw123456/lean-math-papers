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
NAMES = ("AlonTarsi", "CycleTriangleColoring", "CubicEdgeColoring", "PlanarColorSigns", "PlaneFourColorBridge",
         "GridSearch", "FiniteColorLists", "ListColorSearch")
PROJECT_MODULES = [Path("MathPapers/Combinatorics", name + ".lean") for name in NAMES]
PROJECT_MODULES += [Path("MathPapers/Examples", name + ".lean")
                    for name in ("PlanarColorSigns", "PlaneFourColorDomain", "PlaneEdgeSearch")]
INTEGRATION = Path("integrations/fourcolor")
ADAPTER = INTEGRATION / "FromUpstream.lean"
ASSEMBLY = INTEGRATION / "Assemble.lean"
ASSEMBLY_MODULE = Path("MathPapers/Integrations/FourColor/Assemble.lean")
TRANSLATION = INTEGRATION / "Translate.lean"
TRANSLATION_MODULE = Path("MathPapers/Integrations/FourColor/Translate.lean")
MODULE = Path("MathPapers/Integrations/FourColor.lean")
AUDIT = INTEGRATION / "CheckClosed.lean"
REDUCTION_AUDIT = INTEGRATION / "CheckReduction.lean"
PATCH = INTEGRATION / "lean-4.34.patch"
TOOL = INTEGRATION / "check_closed.py"
ENDPOINT = "MathPapers.Integrations.FourColor.corollary_7_5"
SEARCH_ENDPOINT = "MathPapers.Integrations.FourColor.find_plane_edge_coloring"
INPUTS = [*PROJECT_MODULES, TRANSLATION, ASSEMBLY, ADAPTER, AUDIT, REDUCTION_AUDIT, PATCH, TOOL]
COMPILED = [*PROJECT_MODULES, TRANSLATION_MODULE, ASSEMBLY_MODULE, MODULE]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digests(directory, paths):
    return {str(p): hashlib.sha256((directory / p).read_bytes()).hexdigest() for p in paths}


def materialize(directory):
    destinations = {ADAPTER: MODULE, TRANSLATION: TRANSLATION_MODULE, ASSEMBLY: ASSEMBLY_MODULE}
    for path in [*PROJECT_MODULES, TRANSLATION, ASSEMBLY, ADAPTER]:
        target = directory / destinations.get(path, path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((ROOT / path).read_bytes())
    subprocess.run(["git", "apply", "--no-index", str(ROOT / PATCH)],
                   cwd=directory, check=True)


def read_joint_evidence(path):
    """Match a previously checked joint run against the current source bytes, offline."""
    record = json.loads(path.read_text())
    expected = {
        "status": "kernel_checked", "declaration": ENDPOINT, "upstream_commit": REVISION,
        "toolchain": "leanprover/lean4:v4.34.0-rc2", "mathlib_commit": "141f6b6455959bfeb0b2a6b04118031191d62683",
        "source_sha256": digests(ROOT, INPUTS),
    }
    for key, value in expected.items():
        if record.get(key) != value:
            raise ValueError(f"Joint verification record has different {key}: {path}")
    log = record["audit_output"]
    logged_axioms = sorted(line.split()[-1] for line in log if line.startswith("ALON75_AXIOM "))
    if (record["axioms"] != logged_axioms or not set(logged_axioms) <= ALLOWED_AXIOMS
            or "ALON75_CONFIGURATIONS 633" not in log
            or not any(line.startswith(f"{ENDPOINT} depends on ") for line in log)):
        raise ValueError(f"Invalid joint axiom or configuration audit: {path}")
    search_axioms = sorted(line.split()[-1] for line in log if line.startswith("ALON10_AXIOM "))
    if (record.get("plane_edge_search") != {"declaration": SEARCH_ENDPOINT, "axioms": search_axioms}
            or not set(search_axioms) <= ALLOWED_AXIOMS
            or f"{SEARCH_ENDPOINT} -> {ENDPOINT}" not in log
            or not any(line.startswith(f"{SEARCH_ENDPOINT} depends on ") for line in log)):
        raise ValueError(f"Invalid joint plane edge search audit: {path}")
    with tempfile.TemporaryDirectory(prefix="alon-source-check-") as temp:
        compiled = Path(temp)
        materialize(compiled)
        if record["compiled_source_sha256"] != digests(compiled, COMPILED):
            raise ValueError("Joint verification record does not match the compiled source files")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["cache", "bridge", "complete"])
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
        if args.stage == "cache":
            sources = [compiled / p for p in PROJECT_MODULES]
            sources.extend((upstream / "FourColor").rglob("*.lean"))
            imports = {word for path in sources for line in path.read_text().splitlines()
                       if line.startswith("import ") for word in line.split()[1:]
                       if word == "Mathlib" or word.startswith("Mathlib.")}
            subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=upstream, check=True)
            return
        lean_version = subprocess.check_output(["lean", "--version"], cwd=upstream, text=True).strip()
        if "version 4.34.0-rc2," not in lean_version:
            raise SystemExit(f"Incorrect joint Lean compiler: {lean_version}")
        manifest = json.loads((upstream / "lake-manifest.json").read_text())
        pinned_mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        mathlib = upstream / ".lake/packages/mathlib"
        actual_mathlib = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
        if actual_mathlib != pinned_mathlib:
            raise SystemExit(f"Expected mathlib {pinned_mathlib}, found {actual_mathlib}")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=mathlib, check=True)
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=upstream, text=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(compiled), search.strip()]))
        if args.stage == "bridge":
            subprocess.run(["lake", "build", "+FourColor.Combinatorial:olean", "+FourColor.Unavoidability:olean"],
                           cwd=upstream, check=True)
        sources = [*PROJECT_MODULES, TRANSLATION_MODULE, ASSEMBLY_MODULE]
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
                report = {
                    "status": "kernel_checked", "declaration": ENDPOINT,
                    "project_commit": subprocess.check_output(
                        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                    "upstream_commit": REVISION,
                    "toolchain": (upstream / "lean-toolchain").read_text().strip(),
                    "lean_version": lean_version,
                    "mathlib_commit": actual_mathlib,
                    "source_sha256": digests(ROOT, INPUTS),
                    "compiled_source_sha256": digests(compiled, sources),
                    "audit_output": audit_log.splitlines(),
                    "plane_edge_search": {
                        "declaration": SEARCH_ENDPOINT,
                        "axioms": sorted(line.split()[-1] for line in audit_log.splitlines()
                                         if line.startswith("ALON10_AXIOM ")),
                    },
                    "axioms": sorted(line.split()[-1] for line in audit_log.splitlines() if "ALON75_AXIOM " in line),
                }
                if run_id := os.environ.get("GITHUB_RUN_ID"):
                    report["actions_run"] = (f"https://github.com/{os.environ['GITHUB_REPOSITORY']}"
                                             f"/actions/runs/{run_id}/attempts/{os.environ['GITHUB_RUN_ATTEMPT']}")
                args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
