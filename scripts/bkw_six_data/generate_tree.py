"""Generate the search tree and reindexed last-pair membership witnesses."""
from collections import defaultdict
from pathlib import Path
from generate_rows import packed_rows, dest
from independent import mask
from chunks import odd

z=tuple(range(7))
f=((1<<49)-1)^mask(z)^mask(z[1:]+z[:1])
late=defaultdict(lambda:[[],[]])
records=[]
for _,u,g,a in packed_rows(5):
    lo=sum(x[1] for x in records)
    count=0
    for _,v,h,b in packed_rows(6):
        if not u&v:
            key=u|v
            neg=a^b^odd(u&h)^odd((f^key)&(g^h))
            late[key][neg].append(lo+count)
            count+=1
    records.append((lo,count,(u,g,a)))
data=sorted(late.items())
assert len(data)==2709 and sum(r[1] for r in records)==4110
def list_repr(items): return '['+','.join(map(str,items))+']'
def literal(row):
    u,g,bit=row
    return '⟨%d,%d,%s⟩'%(u,g,str(bool(bit)).lower())
def node(left, entry, right):
    key,(positive,negative)=entry
    return '(.node %s ⟨%d,%s,%s⟩ %s)'%(left,key,list_repr(positive),list_repr(negative),right)
declarations=[]
def tree(rows, split, label):
    if not rows:return '.empty'
    i=len(rows)//2
    left=tree(rows[:i],split,label+'l')
    right=tree(rows[i+1:],split,label+'r')
    value=node(left,rows[i],right)
    if len(rows)>=split:
        declarations.append('def '+label+' : Tree := '+value+'\n')
        return label
    return value

if __name__=='__main__':
    root=tree(data,32,'table')
    assert root=='table'
    source=['import MathPapers.Combinatorics.BKWLatinSevenLookup',
            'import MathPapers.Combinatorics.BKWLatinSevenData4','',
            '/-! Each bucket contains the ordinal positions of the actual positive and negative last-row pairs. -/',
            'namespace MathPapers.Combinatorics.BKWLatinSevenTree','',
            'open BKWLatinSevenCertificate', '', 'set_option maxRecDepth 8192','',
            *declarations,
            'theorem sorted : treeSorted table 0 (2^49) = true := by decide','',
            'theorem size : treeSize table = 4110 := by decide','',
            'end MathPapers.Combinatorics.BKWLatinSevenTree','']
    (dest/'BKWLatinSevenTree.lean').write_text('\n'.join(source))
