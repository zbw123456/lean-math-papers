"""Audit the fixed matching service and bind its kernel log to exact source bytes."""
import hashlib
import json
from pathlib import Path
import re
import sys

INPUTS = [
    ".github/workflows/bkw-matching.yml",
    "MathPapers/Combinatorics/BKWMatchingInterface.lean",
    "MathPapers/Combinatorics/BKWMatchingWire.lean",
    *[f"integrations/bkw-matching/{name}" for name in
      ("Decision.lean", "Adapter.lean", "Oracle.lean", "fetch.py", "check_wire.py", "audit.py")],
]
EXPECTED = {
    "MathPapers.BKWMatchingDecision.feasible_iff",
    "MathPapers.BKWMatchingAdapter.decision_correct",
    "MathPapers.BKWMatchingAdapter.wire_decides",
    "MathPapers.BKWMatchingAdapter.call_bound",
    "MathPapers.BKWMatchingAdapter.actual_steps",
    "MathPapers.BKWMatchingService.answer_correct",
    "OAI.BinaryMatching.Raw.InputData.countingRoutine",
    "OAI.BinaryMatching.Raw.InputData.deterministic_approximate_counting",
    "OAI.BinaryMatching.Raw.InputData.runInput_poly",
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def validate_log(text):
    axioms = {name: sorted(a.strip() for a in raw.split(",") if a.strip())
              for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)}
    if set(axioms) != EXPECTED:
        raise ValueError(f"Unexpected axiom audit roots: {set(axioms) ^ EXPECTED}")
    if any(set(names) - {"propext", "Classical.choice", "Quot.sound"} for names in axioms.values()):
        raise ValueError("Unapproved axiom in the matching-machine proof")
    if "BKW_MATCHING_WIRE_OK 4" not in text:
        raise ValueError("Missing live wire checks")
    return axioms

def snapshot(root):
    return {path: sha(root / path) for path in INPUTS}

if __name__ == "__main__":
    root, build = map(Path, sys.argv[1:])
    record = {
        "input_sha256": snapshot(root),
        "upstream_manifest_sha256": sha(build / "source-hashes.json"),
        "upstream_module_count": len(json.loads((build / "source-hashes.json").read_text())),
        "axioms": validate_log((build / "decision.log").read_text()),
    }
    (build / "kernel-inputs.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
