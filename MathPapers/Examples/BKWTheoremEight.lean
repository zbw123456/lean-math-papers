import MathPapers.Combinatorics.BKWEightTime
import MathPapers.Combinatorics.BKWCompleteBipartite

namespace MathPapers.Examples.BKWTheoremEight
open MathPapers.Combinatorics BKWCut BKWEightConfigurations BKWEightAlternating BKWTheoremEight

def square : Multi 4 4 := ⟨#v[0,1,2,3],#v[1,2,3,0],by decide⟩
def triangle : Multi 3 3 := ⟨#v[0,1,2],#v[1,2,0],by decide⟩
def empty : Multi 0 0 := ⟨#v[],#v[],by decide⟩

/-- Left vertices occupy indices below a, right vertices the next b indices. -/
def completeBipartite (a b : ℕ) (_hb : 0<b) : Multi (a+b) (a*b) :=
  BKWCompleteBipartite.graph a b

def k212 := completeBipartite 2 12 (by decide)
def k311 := completeBipartite 3 11 (by decide)

#guard search empty == none
#guard search triangle == some (.edge 0)
#guard (BKWEightTime.run triangle).value == search triangle
#guard findCycle square {0,2} == some Finset.univ
#guard (findCycle triangle {0}).isNone
#guard decide (accepts k212 {2,3} 0) && !decide (accepts k212 {2} 0)
#guard decide (accepts k311 {3,4} 0) && !decide (accepts k311 {3} 0)
#guard match search k212 with | some (.cycle C) => C.card == 4 | _ => false
#guard match search k311 with | some (.alternator U) => U == BKWEightConfigurations.low k311 | _ => false

end MathPapers.Examples.BKWTheoremEight
