"""Optional memory-bounded generator for the 117 middle-row reductions."""
from generate_tree import f, literal, late, odd
from generate_rows import packed_rows

def early_groups():
    groups = []
    for _, u, g, a in packed_rows(2):
        groups.append([(u|v, a^b^odd(u&h)) for _,v,h,b in packed_rows(3) if not u&v])
    return [[x for row in groups[i:i+8] for x in row] for i in range(0,len(groups),8)]

def numerals(m, groups):
    _, u, g, a = m
    out = []
    for group in groups:
        mass = [0,0]
        for v, b in group:
            if u&v: continue
            hits = late.get(f^u^v)
            if hits is None: continue
            neg = 1^a^b^odd(v&g)
            mass[neg] += len(hits[0]);mass[neg^1] += len(hits[1])
        out.append(tuple(mass))
    return out

if __name__ == '__main__':
    import json
    from pathlib import Path
    p=Path(__file__).with_name('middle-row-counts.json')
    ds={tuple(c['row']):(c['positive'],c['negative']) for c in json.loads(p.read_text())}
    e=early_groups()
    for r in packed_rows(4):
        assert tuple(map(sum,zip(*numerals(r,e)))) == ds[r[0]]
    print('117 × 15 independent group subtotals agree; largest group',max(map(len,e)))
