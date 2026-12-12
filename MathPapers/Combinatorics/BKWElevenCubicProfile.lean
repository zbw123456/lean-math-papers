import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWShorePrecolor
import MathPapers.Combinatorics.BKWTwoHighShore

/-! The residual list sizes after edges at easy columns are precoloured. -/
namespace MathPapers.Combinatorics.BKWElevenCubicProfile
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWBalancedOrder BKWTwoHighShore BKWShorePrecolor
variable {n m : ℕ}

def admits (H : Multi n m) (t : Fin n → Bool) :=
  ∀ (V : Input n ℕ) (E : Input m ℕ),
    (∀ x, (if t x then 5 else (star H x).card+2)≤(V.get x).toFinset.card) →
    (∀ e, (star H (preEnd H t e)).card+1≤(E.get e).toFinset.card) →
    ∃ w, totalLegal H V E w

def keep (G : Multi n m) (s : Fin n → Bool) := shoreSet s false ∪ hard G s

end MathPapers.Combinatorics.BKWElevenCubicProfile
