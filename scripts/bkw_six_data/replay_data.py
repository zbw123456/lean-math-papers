"""Recompute the numerical data independently and reproduce each generated Lean module.

Run python3 replay_data.py /path/to/MathPapers/Combinatorics next to the generators
and middle-row-counts.json. It writes only to a temporary directory.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('sources', type=Path, help='directory containing the accepted Lean sources')
args = parser.parse_args()
with tempfile.TemporaryDirectory(prefix='bkw-seven-cycle-') as scratch:
    work = Path(scratch)
    out = work / 'regenerated'
    out.mkdir()
    scripts = ['independent.py','chunks.py','generate_rows.py','generate_tree.py','generate_join_data.py','partition_counts.py','residual_cycles.py']
    for name in scripts:
        shutil.copy(base / name, work / name)
    env = os.environ.copy()
    env['BKW_LATIN_LEAN_OUT'] = str(out)
    for name in ['chunks.py','independent.py','residual_cycles.py','generate_rows.py','generate_tree.py','generate_join_data.py']:
        subprocess.run([sys.executable,str(work/name)], cwd=work, env=env, check=True)
    checksum = hashlib.sha256((work/'middle-row-counts.json').read_bytes()).hexdigest()
    reference = (base/'middle-row-counts.json').read_bytes()
    if (work/'middle-row-counts.json').read_bytes() != reference:
        raise SystemExit('Incorrect middle-row certificate')
    files = sorted(out.glob('BKWLatinSeven*.lean'))
    assert len(files) == 40, len(files)
    for file in files:
        if file.read_bytes() != (args.sources/file.name).read_bytes():
            raise SystemExit('Source regeneration mismatch: '+file.name)
    print(f'{len(files)} generated Lean sources match byte-for-byte; certificate SHA-256 {checksum}')
