import MathPapers.Combinatorics.BKWTwoHighShore

/-! The 4 by 5 case left by the eight-vertex subcubic classification. -/
namespace MathPapers.Combinatorics.BKWCubicNineOrder
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder BKWTwoHighShore
variable {n m : ℕ}

theorem count_high (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤3) :
    2*(shoreSet s true).card + (hard G s).card ≤ 3*(shoreSet s false).card := by
  let R := shoreSet s true
  have one (x : Fin n) : 2+(if 3 ≤ (star G x).card then 1 else 0) ≤ (star G x).card := by
    have := low x
    split <;> omega
  calc
    _ = (∑ _ ∈ R, 2) + ∑ v ∈ R, (if 3 ≤ (star G v).card then 1 else 0) := by
      congr 1
      · simp [R,Nat.mul_comm]
      · exact card_filter ..
    _ = ∑ v ∈ R, (2+(if 3≤(star G v).card then 1 else 0)) := (sum_add_distrib ..).symm
    _ ≤ ∑ v ∈ R, (star G v).card := sum_le_sum (fun x _ => one x)
    _ = ∑ v ∈ shoreSet s false, (star G v).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ ≤ ∑ _ ∈ shoreSet s false, 3 := sum_le_sum (fun x _ => cap x)
    _ = _ := by simp [Nat.mul_comm]

theorem four_five (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤3)
    (l : (shoreSet s false).card≤4) (r : 5≤(shoreSet s true).card) : mixedChoosable G 5 3 := by
  have sum := count_high G s bp low cap
  exact BKWTwoHighShore.mixed G s bp cap (by omega)

theorem subcubic (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤9) : mixedChoosable G 5 4 := by
  apply BKWCoreTransfer.lift_mixed G (D:=3) cap
  let S := core G
  let side := s ∘ embed S
  let H := induced G S
  have bi : twoColor H univ side := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have simpH : simple H := induced_simple G S hs
  have hi (x) : (star H x).card ≤ 3 := (induced_degree G S x).trans ((BKWSectionSeven.degree_le_max G _).trans cap)
  by_cases small : min (shoreSet side false).card (shoreSet side true).card ≤ 3
  · exact unbalanced H simpH side bi (core_minimum G) hi small
  have sum := shore_sum side
  have short := (size_le S).trans ord
  by_cases fits : (shoreSet side false).card=4 ∧ (shoreSet side true).card=4
  · exact BKWCubicHostCover.four_four H simpH side bi (core_minimum G) hi fits.1 fits.2
  intro V E hv he
  have relax := fun e => (by decide : 3≤4).trans (he e)
  rcases le_total (shoreSet side false).card (shoreSet side true).card with left|right
  · exact four_five H side bi (core_minimum G) hi (by omega) (by omega) V E hv relax
  · apply four_five H (fun x => !(side x)) (flip H bi) (core_minimum G) hi _ _ V E hv relax
    · simpa [shoreSet] using (show (shoreSet side true).card≤4 by omega)
    · simpa [shoreSet] using (show 5≤(shoreSet side false).card by omega)

end MathPapers.Combinatorics.BKWCubicNineOrder
