"""Distribute the fixed upstream kernel build. Run in a disposable upstream checkout."""

import argparse
import json
from pathlib import Path
import subprocess
import tarfile

ROOT = Path('FourColor.lean')
OBJECTS = Path('.lake/build/lib/lean')
FINGERPRINTS = Path('.lake/build/fourcolor_fingerprints.json')
PRESENTATIONS = [[7], [8], [5, 6, 9, 10, 11]]
BUCKETS = 5
OUTPUT_SUFFIXES = ('.olean', '.olean.server', '.olean.private', '.ir', '.ilean')


def targets(part):
    if part < len(PRESENTATIONS):
        return [f'FourColor.Present{arity}' for arity in PRESENTATIONS[part]]
    rows = (line.split() for line in Path('scripts/module_cost.tsv').read_text().splitlines()
            if line.startswith('FourColor.'))
    costs = {name: float(seconds) for name, seconds, _ in rows}
    imports = [line.split()[1] for line in Path('FourColor/Reduce/All.lean').read_text().splitlines()
               if line.startswith('import FourColor.Bulk.Cfg.')]
    loads = [0.0] * BUCKETS
    groups = [[] for _ in loads]

    def cost(name):
        stem = name.split('.')[-1]
        if stem.startswith('Hyb'):
            return sum(value for key, value in costs.items()
                       if key.startswith(name) or key == 'FourColor.Mask.Cfg' + stem[3:])
        return costs.get(name, 30)

    for module in sorted(imports, key=lambda n: (-cost(n), n)):
        idx = min(range(BUCKETS), key=loads.__getitem__)
        loads[idx] += cost(module)
        groups[idx].append(module)
    return groups[part - len(PRESENTATIONS)]


def compile_part(part, out):
    # The upstream scheduler follows the imports of FourColor.lean. Only this import-only
    # umbrella is temporary. Its output is discarded and the final job rebuilds the real root.
    subset = targets(part)
    original = ROOT.read_bytes()
    try:
        ROOT.write_text(''.join(f'import {name}\n' for name in subset))
        # The scheduler runs modules larger than the budget alone. Parallel work
        # stays below the physical memory reserved for the compiler on a hosted VM.
        subprocess.run(['scripts/build_pool.py', '--jobs', '3', '--memory', '9'], check=True)
    finally:
        ROOT.write_bytes(original)
    fingerprints = json.loads(FINGERPRINTS.read_text())
    del fingerprints['FourColor']
    out.mkdir(parents=True, exist_ok=True)
    (out / 'modules.json').write_text(json.dumps(fingerprints, sort_keys=True))
    with tarfile.open(out / 'objects.tar.gz', 'w:gz', compresslevel=2) as archive:
        for name in sorted(fingerprints):
            base = OBJECTS / (name.replace('.', '/') + '.olean')
            if not base.is_file():
                raise RuntimeError(f'Missing checked module: {name}')
            for suffix in OUTPUT_SUFFIXES:
                path = base.with_suffix(suffix)
                if path.is_file():
                    archive.add(path, arcname=path.relative_to(OBJECTS), recursive=False)
    print(f'Part {part}: {len(fingerprints)} kernel-checked modules', flush=True)


def combine(snapshots):
    fingerprints = {}
    OBJECTS.mkdir(parents=True, exist_ok=True)
    for i in range(len(PRESENTATIONS) + BUCKETS):
        directory = snapshots / f'part-{i}'
        part = json.loads((directory / 'modules.json').read_text())
        for name, digest in part.items():
            if name == 'FourColor' or not name.startswith('FourColor.'):
                raise RuntimeError(f'Unexpected module: {name}')
            if name in fingerprints and fingerprints[name] != digest:
                raise RuntimeError(f'Different source/option fingerprints for {name}')
        with tarfile.open(directory / 'objects.tar.gz', 'r:gz') as archive:
            for member in archive:
                path = Path(member.name)
                module, dot, suffix = path.name.partition('.')
                dotted = '.'.join((*path.parent.parts, module))
                if (not member.isfile() or path.is_absolute() or '..' in path.parts
                        or dot + suffix not in OUTPUT_SUFFIXES or dotted not in part):
                    raise RuntimeError(f'Unexpected build output: {member.name}')
                if not (OBJECTS / path).exists():
                    archive.extract(member, OBJECTS, filter='data')
        fingerprints.update(part)
    FINGERPRINTS.write_text(json.dumps(fingerprints))
    # The original upstream scheduler recomputes all content IDs and compiles every
    # missing module as well as the genuine Reduce.All, Complete, and umbrella modules.
    subprocess.run(['scripts/build_pool.py', '--jobs', '3', '--memory', '9'], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['part', 'combine'])
    parser.add_argument('directory', type=Path)
    parser.add_argument('--index', type=int, choices=range(len(PRESENTATIONS) + BUCKETS))
    args = parser.parse_args()
    if args.stage == 'part':
        if args.index is None:
            parser.error('part requires --index')
        compile_part(args.index, args.directory)
    else:
        combine(args.directory)


if __name__ == '__main__':
    main()
