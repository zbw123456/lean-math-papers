import MathPapers.Combinatorics.BKWWidthThreshold

/-! No bound on the other shore is needed for the stronger edge budget
at and above maximum degree twice the width minus three, for degree at least four. -/
namespace MathPapers.Combinatorics.BKWWidthLarge
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWWidthThreshold
variable {n m w : ℕ}

theorem power (w : ℕ) (large : 5≤w) : 2*w≤2^(w-2)+2 := by
  induction w,large using Nat.le_induction with
  | base => decide
  | succ w h ih =>
    rw [show w+1-2=w-2+1 by omega,pow_succ]
    omega

theorem critical (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (room : 2*w=maxDegree G+3) (large : 5≤w) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply threshold (k:=1) G hs s bp width (by omega) (by omega)
  have size := power w large
  have bound : maxDegree G+1≤2^(w-2) := by omega
  rw [room]
  calc
    _ < (maxDegree G+1)*(maxDegree G+2) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ bound

theorem directed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (room : 2*(shoreSet s false).card≤maxDegree G+3) (degree : 4≤maxDegree G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  by_cases thin : 2*(shoreSet s false).card≤maxDegree G+2
  · exact boundary G hs s bp rfl thin
  by_cases large : 5≤(shoreSet s false).card
  · exact critical G hs s bp rfl (by omega) large
  have eq : maxDegree G=5 := by omega
  rw [eq]
  exact BKWFourShoreFive.mixed G hs s bp (by omega) eq.le

theorem either (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (room : 2*min (shoreSet s false).card (shoreSet s true).card≤maxDegree G+3)
    (degree : 4≤maxDegree G) : mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  rcases le_total (shoreSet s false).card (shoreSet s true).card with l|r
  · exact directed G hs s bp (by omega) degree
  · apply directed G hs (fun x => !(s x)) (flip G bp) _ degree
    simpa [shoreSet] using (show 2*(shoreSet s true).card≤maxDegree G+3 by omega)

theorem order_bound (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : n≤maxDegree G+(maxDegree G+3)/2) (degree : 4≤maxDegree G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply either G hs s bp _ degree
  have D : maxDegree G ≤ max (shoreSet s false).card (shoreSet s true).card := by
    apply Finset.sup_le
    intro x _
    have bound := degree_le_opposite G hs s bp x
    cases hx : s x
    · rw [hx] at bound
      exact bound.trans (le_max_right _ _)
    · rw [hx] at bound
      exact bound.trans (le_max_left _ _)
  have := shore_sum s
  omega

end MathPapers.Combinatorics.BKWWidthLarge
