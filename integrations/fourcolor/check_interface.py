"""Check the Alon adapter against five verbatim upstream interface excerpts."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REVISION = "3db71e0a786a1f19be04c5266fe3d06fed216885"
SOURCES = {
    "Color": ("7c693678b9c95facceb5d1c0295de54b5965991c62b1f9cbd1a42fdb4481ede0", [(39, 41)]),
    "Perm": ("417a61b96d6ac743b653bb5c2e06e0b23a35ca19d966a08d2b47b6a97db57b95", [(102, 102)]),
    "Hypermap": ("c69b8d55d06e78a2faa27ce8921d334910547c410817eb947652730c320d41de", [
        (125, 133), (211, 211), (222, 222), (245, 246), (249, 249), (291, 291),
        (294, 295), (299, 299), (307, 307),
    ]),
    "Geometry": ("a375bf0d5b3ac21298c4cc55224770007f0a5ee45219fb7e5844a0eff8868bab", [(204, 204), (1311, 1315)]),
    "Coloring": ("e5f7cc6351fb6380fc15e51f84c4efe16af31e221ac84f453892bfa21b48512d", [(72, 76), (79, 79)]),
}
def upstream_excerpts(directory, offline):
    excerpts = []
    for name, (digest, ranges) in SOURCES.items():
        path = directory / (name + ".lean")
        if path.exists() or offline:
            data = path.read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/corun1024/4ct/{REVISION}/FourColor/{name}.lean"
            with urllib.request.urlopen(url, timeout=30) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {path}")
        if not path.exists():
            directory.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        lines = data.decode("utf-8").splitlines(keepends=True)
        for start, end in ranges:
            excerpts.append("".join(lines[start - 1:end]))
    return excerpts


def check_source(excerpts):
    # Install the original namespace and variable binders surrounding the quoted declarations.
    prefix = ("import MathPapers.Combinatorics.PlaneFourColorBridge\n"
              "namespace FourColor\nopen Equiv Equiv.Perm\nvariable {D : Type*}\n")
    prefix += "".join(excerpts[:3]) + "namespace Hypermap\nvariable (G : Hypermap D)\n"
    prefix += "".join(excerpts[3:]) + "end Hypermap\nend FourColor\n"

    # Compile the same translation used by the closed theorem, without rewriting its proof.
    translation = (HERE / "Translate.lean").read_text()
    translation = translation[translation.index("namespace MathPapers.Integrations.FourColor"):]
    return prefix + translation + "\n#print axioms MathPapers.Integrations.FourColor.translate\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="existing FourColor source directory, run offline")
    args = parser.parse_args()
    directory = args.source_dir or Path(tempfile.gettempdir()) / ("alon-fourcolor-" + REVISION)
    source = check_source(upstream_excerpts(directory, offline=args.source_dir is not None))
    lake = ["bash", str(ROOT / "scripts" / "lake.sh")]
    subprocess.run(lake + ["build", "MathPapers.Combinatorics.PlaneFourColorBridge"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as work:
        unit = Path(work) / "InterfaceCheck.lean"
        unit.write_text(source)
        subprocess.run(lake + ["env", "lean", "-DwarningAsError=true", str(unit)], cwd=ROOT, check=True)
    print(f"Checked 5 upstream files at {REVISION}. External finite 4CT supplied as a parameter.")


if __name__ == "__main__":
    main()
