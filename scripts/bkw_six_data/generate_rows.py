"""Generate small raw-mask constants in Lean's structural permutation order."""
from pathlib import Path
import os
from independent import mask, parity
from chunks import above,odd

dest = Path(os.environ.get('BKW_LATIN_LEAN_OUT', Path(__file__).parent / 'MathPapers' / 'Combinatorics'))
def insert_perms(xs):
    if not xs: return [()]
    first, *rest = xs
    return [p[:k]+(first,)+p[k:] for p in insert_perms(rest) for k in range(len(p)+1)]
def packed_rows(i):
    labels = tuple(range(7))
    fixed = mask(labels) | mask(labels[1:] + labels[:1])
    out=[]
    for p in insert_perms([x for x in labels if x != i]):
        r=(i,)+p
        u,g=mask(r),above(r)
        if not u & fixed:
            b=parity(r)^odd(fixed&g)
            out.append((r,u,g,b))
    return out

if __name__ == '__main__':
    for i in range(5):
        d = packed_rows(i+2)
        name='BKWLatinSevenData'+str(i)
        lines=['import MathPapers.Combinatorics.' + ('BKWLatinSevenData'+str(i-1) if i else 'BKWLatinSevenJoin'),
               '', '/-! Cached row masks in the structural permutation order. -/',
               f'namespace MathPapers.Combinatorics.{name}',
               '', 'open BKWLatinSevenFiber BKWLatinSevenCatalogue BKWLatinSevenJoin', '',
               'set_option maxRecDepth 8192', 'set_option maxHeartbeats 1500000','']
        groups = [d[k:k+8] for k in range(0,len(d),8)]
        for t, group in enumerate(groups):
            lines+= [f'def labels{t} : List (List X) := [']
            lines+=['  ['+','.join(map(str,row))+']'+(',' if n+1<len(group) else ']')
                    for n,(row,*_) in enumerate(group)]
            lines+=['',f'def terms{t} : List Term := [']
            lines+=['  ⟨%d,%d,%s⟩%s'%(u,g,str(bool(b)).lower(),',' if k+1<len(group) else ']')
                    for k,(_,u,g,b) in enumerate(group)]
            lines+=['',f'theorem block_{t} : labels{t}.map rowTerm = terms{t} := by decide','']
        labels=' ++ '.join(f'labels{t}' for t in range(len(groups)))
        terms=' ++ '.join(f'terms{t}' for t in range(len(groups)))
        lines += [f'def labels : List (List X) := {labels}', '',
                  f'def rows : List Term := {terms}', '',
                  f'theorem listed : quick {i} = labels := by decide', '',
                  f'theorem checked : rowTerms {i} = rows := by',
                  '  rw [rowTerms,listed]','  simp only [labels,rows,List.map_append,'+
                    ','.join(f'block_{t}' for t in range(len(groups)))+']','',
                  f'end MathPapers.Combinatorics.{name}','']
        (dest / (name+'.lean')).write_text('\n'.join(lines))
