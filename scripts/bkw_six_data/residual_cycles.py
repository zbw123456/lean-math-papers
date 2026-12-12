"""Independent finite check by coloring the cycles of the final two missing rows."""
from collections import Counter
import itertools
import json
from pathlib import Path

def sign(p):
    return sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2

def canonical(rows, n):
    # Each column and symbol is incident to two remaining (column,symbol) cells.
    assert n==7 and len(rows)==n-2
    missing=[tuple(v for v in range(n) if all(r[j]!=v for r in rows)) for j in range(n)]
    opposite=[[j for j in range(n) if v in missing[j]] for v in range(n)]
    assert all(len(e)==2 for e in missing+opposite)
    a=[-1]*n
    b=[-1]*n
    cycles=[]
    for start in range(n):
        if a[start]>=0:continue
        j=start
        v=5 if start==0 else min(missing[start])
        length=0
        while a[j]<0:
            x,y=missing[j]
            a[j]=v
            b[j]=y if v==x else x
            l,r=opposite[v]
            j=r if j==l else l
            x,y=missing[j]
            v=y if v==x else x
            length+=1
        assert j==start
        cycles.append(length)
    assert a[0]==5 and b[0]==6 and sorted(a)==sorted(b)==list(range(n))
    return rows+[tuple(a),tuple(b)],cycles

def main():
    identity=tuple(range(7));rot=identity[1:]+identity[:1]
    permutations=list(itertools.permutations(identity))
    signs={r:sign(r) for r in permutations}
    rows={i:[r for r in permutations if r[0]==i and all(x!=j and x!=rot[j] for j,x in enumerate(r))]
          for i in [2,3,4]}
    marg={r:[0,0] for r in rows[4]}
    partials=0
    shapes=Counter()
    for a in rows[2]:
        for b in rows[3]:
            if any(x==y for x,y in zip(a,b)):continue
            for m in rows[4]:
                if any(v==x or v==y for v,x,y in zip(m,a,b)):continue
                square,cycles=canonical([identity,rot,a,b,m],7)
                base=(sum(signs[r] for r in square)+sum(signs[c] for c in zip(*square)))%2
                completions=2**(len(cycles)-1)
                # Reversing a free cycle changes two row permutation signs
                # by the same factor and swaps entries in precisely length columns.
                if any(c%2 for c in cycles[1:]):
                    marg[m][0]+=completions//2
                    marg[m][1]+=completions//2
                else:
                    marg[m][base]+=completions
                partials+=1
                shapes[tuple([cycles[0],*sorted(cycles[1:])])]+=1
    cert=json.loads(Path(__file__).with_name('middle-row-counts.json').read_text())
    assert marg=={tuple(x['row']):[x['positive'],x['negative']] for x in cert}
    positive,negative=map(sum,zip(*marg.values()))
    print('Five-row prefixes',partials,'distinguished cycle lengths and remaining lengths',sorted(shapes.items()))
    print('Independent terminal-cycle check',positive,negative,positive-negative,'all 117 marginals agree')

if __name__=='__main__':main()
