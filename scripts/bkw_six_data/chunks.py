"""Small signed certificates, indexed by the middle row in lexicographic order."""
from collections import defaultdict
from pathlib import Path
from itertools import permutations
import json
from independent import mask, parity


def above(row):
    return sum(((127 ^ ((2 << v) - 1)) << (7 * j)) for j, v in enumerate(row))


def odd(value):
    return value.bit_count() & 1


def main():
    labels = tuple(range(7))
    rot = labels[1:] + labels[:1]
    fixed = mask(labels) | mask(rot)
    available = ((1 << 49) - 1) ^ fixed
    rows = {i: [] for i in range(2, 7)}
    for perm in permutations(labels):
        key = mask(perm)
        if perm[0] in rows and not key & fixed:
            gt = above(perm)
            rows[perm[0]].append((perm, key, gt, parity(perm) ^ odd(fixed & gt)))
    def pairs(i, j):
        for _, u, g, a in rows[i]:
            for _, v, h, b in rows[j]:
                if not u & v:
                    yield u | v, g ^ h, a ^ b ^ odd(u & h)
    late = defaultdict(lambda: [0, 0])
    for key, gt, sign in pairs(5, 6):
        # The three earlier free rows together cover exactly available minus key.
        late[key][sign ^ odd((available ^ key) & gt)] += 1
    early = list(pairs(2, 3))
    start = parity(labels) ^ parity(rot) ^ odd(mask(labels) & above(rot))
    chunks = []
    for mid, m, gt, sign in rows[4]:
        counts = [0, 0]
        for u, _, a in early:
            if u & m:
                continue
            c = late.get(available ^ m ^ u)
            if c is not None:
                bit = start ^ sign ^ a ^ odd(u & gt)
                counts[bit] += c[0]
                counts[bit ^ 1] += c[1]
        chunks.append({'row':list(mid), 'positive':counts[0], 'negative':counts[1]})
    dest = Path(__file__).with_name('middle-row-counts.json')
    dest.write_text(json.dumps(chunks, separators=(',', ':')) + '\n')
    p, n = [sum(c[k] for c in chunks) for k in ('positive','negative')]
    print('middle rows', len(chunks), 'early pairs', len(early), 'late masks', len(late),
          'uncancelled', sum(a != b for a,b in late.values()))
    print('positive', p, 'negative', n, 'signed', p-n, 'certificate bytes', dest.stat().st_size)


if __name__ == '__main__':
    main()
