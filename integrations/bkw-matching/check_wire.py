"""Smoke-test the real line server on empty, singleton, and two-vertex inputs."""
import subprocess

def numeral(n):
    bits = bin(n)[2:][::-1] if n else ""
    return "0" * len(bits) + "1" + bits

def query(n, edges):
    return numeral(n) + numeral(len(edges)) + "".join(numeral(i) + numeral(j) + numeral(1) for i, j in edges)

cases = [(0, [], "1"), (1, [], "0"), (2, [], "0"), (2, [(0, 1)], "1")]
data = "\n".join([query(n, es) for n, es, _ in cases] + [".", ""])
result = subprocess.run(["lake", "env", "lean", "--run", "Oracle.lean"], input=data,
                        text=True, capture_output=True, check=True, timeout=90)
if result.stdout.splitlines() != [yes for _, _, yes in cases]:
    raise SystemExit(f"Unexpected matching-service responses: {result.stdout!r}")
print("BKW_MATCHING_WIRE_OK 4")
