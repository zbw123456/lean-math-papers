import MathPapers.Combinatorics.BKWTenHighOrder
import MathPapers.Combinatorics.ACKResidualShore

/-! On eleven vertices, if both shores are too large for the thin-shore
bound and the maximum degree is at least six, a first shore of size four
allows the binary residual-list argument. A first shore of size five
fits inside the existing rectangle theorem. -/
namespace MathPapers.Combinatorics.BKWElevenLarge
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents
variable {n m : ℕ}

theorem ordered (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (high : 6≤maxDegree G) (shores : (shoreSet s false).card≤(shoreSet s true).card) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  have sum := shore_sum s
  by_cases thin : 2*(shoreSet s false).card≤maxDegree G+1
  · intro V E hv he
    exact thin_shore G hs s bp thin V E hv (fun e => (Nat.le_succ _).trans (he e))
  by_cases four : (shoreSet s false).card=4
  · intro V E hv he
    apply ACKResidualShore.mixed G s hs bp _ (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))
    rw [four]
    omega
  · apply single_rectangle G s hs bp
    intro _
    change (shoreSet s false).card<maxDegree G ∧ (shoreSet s true).card≤maxDegree G
    omega

theorem high (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (degree : 6≤maxDegree G) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
  · exact ordered G hs s bp ord degree left
  · apply ordered G hs (fun x => !(s x)) (flip G bp) ord degree
    simpa [shoreSet] using right

end MathPapers.Combinatorics.BKWElevenLarge
