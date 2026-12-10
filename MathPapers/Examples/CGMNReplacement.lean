import MathPapers.Combinatorics.CGMNReplacementBounds
import MathPapers.Combinatorics.CGMNReplacementDegrees
import MathPapers.Combinatorics.CGMNBlockPalette

namespace MathPapers.Examples.CGMNReplacement

open MathPapers.Combinatorics BKWCut CGMNReplacement CGMNReplacementBounds BKWSevenChoice
open CompleteTotalLists Finset

def k4 : Multi 4 6 := ⟨#v[0,0,0,1,1,2],#v[1,2,3,2,3,3],by decide⟩

theorem k4_regular : ∀ i, (BKWCut.star k4 i).card = 3 := by decide

-- The four cubic blocks of Noel's graph have 20 vertices and 30 edges.
example : Fintype.card (Vertex 4 3) = 20 ∧ Fintype.card (Edge 4 6 3) = 30 := by
  rw [CGMNReplacementDegrees.vertex_count,CGMNReplacementDegrees.edge_count]; decide

example : let J := graph k4 (number k4 k4_regular)
          IsLeast {k | ordinaryColorable J k} 4 ∧ totalChoosable J 5 := by
  exact regular_replacement_bounds k4 (by decide) (by decide) k4_regular

-- A loopless base with three parallel edges also meets the two upper bounds.
def parallelBase : Multi 2 3 := ⟨#v[0,0,0],#v[1,1,1],by decide⟩

theorem parallel_regular : ∀ i, (BKWCut.star parallelBase i).card = 3 := by decide

example : let J := graph parallelBase (number parallelBase parallel_regular)
          IsLeast {k | ordinaryColorable J k} 4 ∧ totalChoosable J 5 := by
  exact regular_replacement_bounds parallelBase (by decide) (by decide) parallel_regular

-- Proposition 7 includes the empty family; Proposition 3 uses a private
-- vertex for its necessary lower bound and assumes a nonempty base.
example (p : Numbering (⟨#v[],#v[],by intro e; exact Fin.elim0 e⟩ : Multi 0 0) 3) :
    totalChoosable (graph _ p) 5 := proposition_7 _ p (by decide)

end MathPapers.Examples.CGMNReplacement
