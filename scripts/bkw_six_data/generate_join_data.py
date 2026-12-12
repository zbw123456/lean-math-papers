"""Checked chunks for the actual early and late enumerations, and final marginals."""
import json
from pathlib import Path
from generate_rows import packed_rows, dest
from generate_tree import records,literal,odd
from partition_counts import early_groups,numerals

here=Path(__file__).parent
checks=json.loads((here/'middle-row-counts.json').read_text())
marg={tuple(k['row']):(k['positive'],k['negative']) for k in checks}

def declarations(name, prev, extra=()):
    return ['import MathPapers.Combinatorics.'+prev]+['import MathPapers.Combinatorics.'+k for k in extra]+[
        '', '/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/',
        'namespace MathPapers.Combinatorics.'+name, '',
        'open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate',
        '  BKWLatinSevenLookup BKWLatinSevenJoinSum','',
        'set_option maxRecDepth 8192','set_option maxHeartbeats 2500000','']

def close(name,lines):
    path = dest/(name+'.lean')
    text = '\n'.join(lines+['','end MathPapers.Combinatorics.'+name,''])
    if not path.exists() or path.read_text()!=text: path.write_text(text)

def nest(f, xs, last):
    for elem in reversed(xs): last=f+' '+elem+' ('+last+')'
    return last

def leftnest(f,xs):
    result=xs[0]
    for x in xs[1:]:result=f+' ('+result+') '+x
    return result

def listcat(xs): return ' ++ '.join(xs)
def out_named(s):return s+'.rows'

H='BKWLatinSevenTree.table'
C='BKWLatinSevenData'
total_groups=range(15)
per=2
names={}
prior='BKWLatinSevenTree'
for first in range(0,len(total_groups),per):
    ns='BKWLatinSevenLast'+str(first//per); lines=declarations(ns,prior,['BKWLatinSevenChunks'] if not first else [])
    for g in range(first,min(first+per,len(total_groups))):
        saved=[]
        idx=8*g
        for j,(start,count,row) in enumerate(records[idx:idx+8],start=idx):
            mark='witness_'+str(j)
            lines += [f'theorem {mark} : Pass {H} {start} {count}',
                      f'    (partners {literal(row)} {C}4.rows) := by decide','']
            saved.append(mark)
        n=sum(r[1] for r in records[idx:idx+8]); i=records[idx][0]
        name='group_'+str(g)
        lines += [f'theorem {name} : Pass {H} {i} {n} (pairs {C}3.terms{g} {C}4.rows) := by',
                  '  exact '+ nest('pass_cons',saved,'show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _'),'']
        names[g]=ns+'.'+name
    close(ns,lines); prior=ns
ns='BKWLatinSevenLastTable';lines=declarations(ns,prior)
lines += [f'theorem checked : Pass {H} 0 4110 lastPairs := by',
          f'  rw [lastPairs,{C}3.checked,{C}4.checked]', '  exact '+
          nest('pass_pairs_append',[names[g] for g in list(total_groups)[:-1]],names[14]),'',
          f'theorem certified (m : Term) : chunk m = total (firstPairs.map compress) (score {H} m) := by',
          '  apply chunk_from_table _ _ _ BKWLatinSevenTree.sorted',
          '  rw [BKWLatinSevenTree.size]','  exact checked']
close(ns,lines);prior=ns
names={}
base_early=packed_rows(2)
for first in range(0,len(total_groups),per):
    ns='BKWLatinSevenEarly'+str(first//per); lines=declarations(ns,prior)
    for g in range(first,min(first+per,len(total_groups))):
        vals=[]; cached=[]
        for j,(_,u,gmask,a) in enumerate(base_early[8*g:8*g+8],start=8*g):
            early=[(u|v,a^b^odd(u&h)) for _,v,h,b in packed_rows(3) if not u&v]
            key='entries'+str(j); valid='row_'+str(j)
            lines += [f'def {key} : List Early := [']
            lines += ['  ⟨%d,%s⟩%s'%(k,str(bool(bit)).lower(),',' if h+1<len(early) else ']')
                      for h,(k,bit) in enumerate(early)]
            lines += ['',f'theorem {valid} : rowEarly {literal((u,gmask,a))} {C}1.rows = {key} := by decide','']
            vals.append(key);cached.append(valid)
        group='entriesGroup'+str(g);ag='group_'+str(g)
        lines += [f'def {group} : List Early := '+listcat(vals),'',
                  f'theorem {ag} : (pairs {C}0.terms{g} {C}1.rows).map compress = {group} := by',
                  '  simp only ['+','.join([C+'0.terms'+str(g),group,'early_cons']+cached)+']',
                  '  simp [pairs]','']
        names[g]=(ns+'.'+ag,ns+'.'+group)
    close(ns,lines);prior=ns
ns='BKWLatinSevenFirstTable';lines=declarations(ns,prior)
lines += ['def entries : List Early := '+listcat([names[g][1] for g in total_groups]),'',
          'theorem checked : firstPairs.map compress = entries := by',
          f'  rw [firstPairs,{C}0.checked,{C}1.checked]',
          '  simp only ['+','.join([C+'0.rows','entries','early_append']+[names[g][0] for g in total_groups])+']']
lines += ["", "theorem total_glue {α : Type} {a b : List α} {f : α → Tally} {x y : Tally}",
          "    (ha : total a f = x) (hb : total b f = y) : total (a++b) f = x+y := by",
          "  calc total (a++b) f = total a f + total b f := by simp [total]",
          "       _ = _ := congrArg₂ (·+·) ha hb", "",
          "theorem total_step {α : Type} {a : α} {xs : List α} {f : α → Tally} {x y : Tally}",
          "    (ha : f a = x) (hb : total xs f = y) : total (a::xs) f = x+y := by",
          "  calc total (a::xs) f = f a + total xs f := by simp [total]",
          "       _ = _ := congrArg₂ (·+·) ha hb", "",
          "theorem total_done {α : Type} (f : α → Tally) : total [] f = 0 := rfl", "",
          "theorem certify_row {m : Term} {c : Tally}",
          f"    (h : total entries (score {H} m) = c) : chunk m = c :=",
          f"  (BKWLatinSevenLastTable.certified m).trans ((congrArg (fun xs => total xs (score {H} m)) checked).trans h)"]
args=" ".join("v"+str(i) for i in total_groups)
lines += ["",f"theorem combine_entries {{f : Early → Tally}} {{{args} : Tally}}"]
for i in total_groups:
    lines += [f"    (h{i} : total BKWLatinSevenEarly{i//2}.entriesGroup{i} f = v{i})"]
value=" + ".join("v"+str(i) for i in total_groups)
lines += ["    : total entries f = "+value+" := by",
          "  simp only [entries, show ∀ a b, total (a++b) f = total a f + total b f from fun a b => by simp [total],",
          "    "+",".join('h'+str(i) for i in total_groups)+"]"]
close(ns,lines);prior=ns
names={}
middle=packed_rows(4)
groups=early_groups()
for g in total_groups:
    ns='BKWLatinSevenCount'+str(g);lines=declarations(ns,prior)
    vals=[];acks=[]
    for j,(r,u,h,b) in enumerate(middle[g*8:g*8+8],start=g*8):
        a,bn=marg[r]; m=literal((u,h,b));name='row_'+str(j)
        subtotal = numerals((r,u,h,b),groups)
        assert tuple(map(sum,zip(*subtotal)))==(a,bn)
        parts=[]
        lines += [f'theorem {name} : total BKWLatinSevenFirstTable.entries (score {H} {m}) = ({a},{bn}) := by']
        for t,(pp,nn) in enumerate(subtotal):
            part=f"part_{j}_{t}"
            entries=f"BKWLatinSevenEarly{t//2}.entriesGroup{t}"
            lines += [f"  have {part} : total {entries} (score {H} {m}) = ({pp},{nn}) := by decide"]
            parts.append(part)
        args=" ".join(f"(v{i} := ({pp},{nn}))" for i,(pp,nn) in enumerate(subtotal))
        lines += [f'  exact BKWLatinSevenFirstTable.combine_entries (f := score {H} {m})',
                  "    "+args,"    "+" ".join(parts),""]
        vals.append((a,bn));acks.append('(BKWLatinSevenFirstTable.certify_row '+name+')')
    p,n=tuple(map(sum,zip(*vals)));k='group_'+str(g)
    lines += [f'theorem {k} : total {C}2.terms{g} chunk = ({p},{n}) :=',
              '  '+nest('BKWLatinSevenFirstTable.total_step',acks,'BKWLatinSevenFirstTable.total_done chunk')]
    close(ns,lines);prior=ns;names[g]=ns+'.'+k
ns='BKWLatinSevenValue';lines=declarations(ns,prior)
lines += ['open BKWLatinSevenCorrect','open scoped BigOperators','',
          'theorem tally : counts = (28512,26208) := by',
          '  change total (rowTerms 2) chunk = _',
          f'  apply (congrArg (fun xs => total xs chunk) {C}2.checked).trans',
          '  exact '+leftnest('BKWLatinSevenFirstTable.total_glue',[names[g] for g in total_groups]),'',
          'theorem signed_count : (∑ a : Fiber, ((BKWLatinSign.sign a.val.val.val : ℤˣ) : ℤ)) = 2304 :=',
          '  signed_correct.trans ((congrArg balance tally).trans (by decide))','',
          'theorem populations : (∑ a : Fiber, unitTally (BKWLatinSign.sign a.val.val.val)) = (28512,26208) :=',
          '''  fiber_tally.trans tally''','',
          'theorem fiber_card : Fintype.card Fiber = 54720 :=',
          '  card_from_counts (fun a : Fiber => BKWLatinSign.sign a.val.val.val) (28512,26208) populations','',
          'theorem positive_card : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = 1} = 28512 :=',
          '  positive_card_eq.trans (congrArg Prod.fst tally)','',
          'theorem negative_card : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = -1} = 26208 :=',
          '  negative_card_eq.trans (congrArg Prod.snd tally)']
close(ns,lines)
