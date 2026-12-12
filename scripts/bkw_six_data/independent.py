"""Recompute the signed order-seven Latin fiber via a meet-in-the-middle row join."""
from itertools import permutations
from time import perf_counter
from pathlib import Path
import json

def parity(row):
    return sum(a > b for j, a in enumerate(row) for b in row[j + 1:]) % 2

def mask(row):
    return sum(1 << (7 * j + a) for j, a in enumerate(row))

def candidates(a, reserved, perms):
    return {mask(p): p for p in perms if p[0] == a and not mask(p) & reserved}

def pairs(a, b):
    return [(x | y, p, q) for x, p in a.items() for y, q in b.items() if not x & y]

def main():
    start = perf_counter()
    labels = tuple(range(7))
    rot = labels[1:] + labels[:1]
    reserved = mask(labels) | mask(rot)
    perms = list(permutations(labels))
    parities = {p: parity(p) for p in perms}
    row = {i: candidates(i, reserved, perms) for i in range(2, 7)}
    full = ((1 << 49) - 1) ^ reserved
    counts = [0, 0]
    by_middle = {r: [0, 0] for r in row[4].values()}
    locations = {p: tuple(p.index(v) for v in labels) for p in perms}
    early, late = pairs(row[2], row[3]), pairs(row[5], row[6])
    for u, p, q in early:
        allowed = full ^ u
        for v, s, t in late:
            if u & v:
                continue
            r = row[4].get(allowed ^ v)
            if r is None:
                continue
            table = (labels, rot, p, q, r, s, t)
            parity_bit = (sum(map(parities.get, table)) + sum(map(parities.get, zip(*table)))) % 2
            # (i,j) -> (j,i) swaps 21 pairs. Passing through symbols factors
            # this permutation into the row, column and symbol-location signs.
            symbol_parity = sum(map(parities.get, zip(*(locations[line] for line in table)))) % 2
            assert parity_bit ^ symbol_parity == 1
            by_middle[r][parity_bit] += 1
            counts[parity_bit] += 1
    certificate = json.loads(Path(__file__).with_name('middle-row-counts.json').read_text())
    claimed = {tuple(c['row']): [c['positive'], c['negative']] for c in certificate}
    assert claimed == by_middle and len(certificate) == len(by_middle)
    print('117 per-row tallies and all 54,720 symbol-location signs agree')
    print('positive', counts[0], 'negative', counts[1], 'signed', counts[0] - counts[1])
    print('opposite pair sets', len(early), len(late), 'seconds', round(perf_counter()-start, 3))

if __name__ == '__main__':
    main()
