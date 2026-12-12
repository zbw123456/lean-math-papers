import MathPapers.Combinatorics.BKWWidthFour

/-! Eliminate the deficit parameter from the volume criterion and replace
the width by an upper bound depending on order and maximum degree. -/
namespace MathPapers.Combinatorics.BKWWidthOrder
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWWidthThreshold
variable {n m w : ℕ}

def enough (w d : ℕ) := 2*w ≤ 2^(2*d+4-3*w)

theorem mono {u d : ℕ} (le : u≤w) (h : enough w d) : enough u d :=
  (Nat.mul_le_mul_left 2 le).trans (h.trans (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left 3 le) _)))

theorem direct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (h : enough w (maxDegree G)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  by_cases thin : 2*w≤maxDegree G+2
  · exact boundary G hs s bp width thin
  let k := 2*w-(maxDegree G+2)
  have room : 2*w=maxDegree G+2+k := by unfold k; omega
  unfold enough at h
  have depth : 2*k≤w := by
    by_contra! no
    rw [show 2*maxDegree G+4-3*w=0 by omega,pow_zero] at h
    omega
  rw [show 2*maxDegree G+4-3*w=w-2*k by omega] at h
  apply threshold G hs s bp width room.le depth
  have bound := Nat.mul_le_mul_right (maxDegree G) h
  rw [Nat.mul_add]
  have := Nat.two_pow_pos (w-2*k)
  omega

theorem either (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (h : enough (min (shoreSet s false).card (shoreSet s true).card) (maxDegree G)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  rcases le_total (shoreSet s false).card (shoreSet s true).card with l|r
  · rw [min_eq_left l] at h
    exact direct G hs s bp rfl h
  · rw [min_eq_right r] at h
    apply direct G hs (fun x => !(s x)) (flip G bp) _ h
    simp [shoreSet]

theorem width_bound (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) :
    min (shoreSet s false).card (shoreSet s true).card ≤ n-maxDegree G := by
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

theorem order_bound (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (h : 2*(n-maxDegree G) ≤ 2^(5*maxDegree G+4-3*n)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply either G hs s bp
  apply mono (width_bound G hs s bp)
  unfold enough
  by_cases small : n≤maxDegree G
  · simp [Nat.sub_eq_zero_of_le small]
  rwa [show 2*maxDegree G+4-3*(n-maxDegree G)=5*maxDegree G+4-3*n by omega]

theorem twenty (G : Multi 20 m) (hs : simple G) (s : Fin 20 → Bool) (bp : twoColor G univ s)
    (d : maxDegree G=12) : mixedChoosable G 14 12 := by
  have h := order_bound G hs s bp (by rw [d]; decide)
  rwa [d] at h

theorem previous_fails : ¬enough 7 10 ∧ enough 8 12 := by unfold enough; decide

end MathPapers.Combinatorics.BKWWidthOrder
