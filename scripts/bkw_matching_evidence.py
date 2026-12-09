"""Offline cross-check of the two kernels' common graph interface and wire evidence."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
AUDIT_PATH = ROOT / "integrations/bkw-matching/audit.py"
spec = importlib.util.spec_from_file_location("bkw_service_audit", AUDIT_PATH)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
DIR = ROOT / "reports/bkw-matching"

def checked():
    provenance = json.loads((DIR / "run.json").read_text())
    inputs = json.loads((DIR / "kernel-inputs.json").read_text())
    modules = json.loads((DIR / "source-hashes.json").read_text())
    if (provenance["conclusion"] != "success"
            or provenance["toolchain"] != "leanprover/lean4:v4.34.1"
            or not re.fullmatch(r"[a-f\d]{40}", provenance["head_sha"])
            or provenance["upstream_commit"] != "231fff3d84657fd4e36282e32c099d048bbe6b68"
            or not re.fullmatch(r"https://github\.com/zbw123456/lean-math-papers/actions/runs/\d+", provenance["actions_run"])):
        raise ValueError("Unexpected BKW machine-verification provenance")
    if inputs["input_sha256"] != audit.snapshot(ROOT):
        raise ValueError("BKW matching code changed since the external kernel verification")
    if (inputs["upstream_manifest_sha256"] != audit.sha(DIR / "source-hashes.json")
            or inputs["upstream_module_count"] != len(modules)
            or "OAI.Computability.MatchingCount.BinarySolve" not in modules
            or not all(re.fullmatch(r"[a-f\d]{64}", digest) for digest in modules.values())):
        raise ValueError("Invalid BKW matching source manifest")
    if inputs["axioms"] != audit.validate_log((DIR / "decision.log").read_text()):
        raise ValueError("BKW machine axiom or wire evidence mismatch")
    return {**provenance, "upstream_module_count": len(modules), "axiom_roots": len(inputs["axioms"]),
            "artifact_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(DIR.iterdir()) if p.is_file()}}

if __name__ == "__main__":
    print(json.dumps(checked(), ensure_ascii=False))
