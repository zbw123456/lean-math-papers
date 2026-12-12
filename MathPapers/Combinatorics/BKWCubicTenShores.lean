import MathPapers.Combinatorics.BKWMixedNine

/-! Reduce subcubic cores on ten vertices to a board with five
vertices on each shore.  The unbalanced estimates hold at any order. -/
namespace MathPapers.Combinatorics.BKWCubicTenShores
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder
variable {n m : ℕ}

theorem imbalanced (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤3)
    (imbalance : 3*(shoreSet s false).card≤2*(shoreSet s true).card+2) :
    mixedChoosable G 5 3 := by
  have count := BKWCubicNineOrder.count_high G s bp low cap
  exact BKWTwoHighShore.mixed G s bp cap (by omega)

theorem small_shore (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤3)
    (small : min (shoreSet s false).card (shoreSet s true).card≤4) : mixedChoosable G 5 4 := by
  by_cases thin : min (shoreSet s false).card (shoreSet s true).card≤3
  · exact unbalanced G hs s bp low cap thin
  by_cases square : (shoreSet s false).card=4 ∧ (shoreSet s true).card=4
  · exact BKWCubicHostCover.four_four G hs s bp low cap square.1 square.2
  intro V E hv he
  have relax := fun e => (by decide : 3≤4).trans (he e)
  rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
  · exact imbalanced G s bp low cap (by omega) V E hv relax
  · apply imbalanced G (fun x => !(s x)) (flip G bp) low cap _ V E hv relax
    simpa [shoreSet] using (show 3*(shoreSet s true).card≤2*(shoreSet s false).card+2 by omega)

theorem reduce_balanced
    (board : ∀ {k t} (H : Multi k t), simple H → ∀ (c : Fin k → Bool), twoColor H univ c →
      (∀ x, 2≤(star H x).card) → (∀ x, (star H x).card≤3) →
      (shoreSet c false).card=5 → (shoreSet c true).card=5 → mixedChoosable H 5 4)
    (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤10) : mixedChoosable G 5 4 := by
  apply BKWCoreTransfer.lift_mixed G (D:=3) cap
  let S := core G
  let H := induced G S
  let c := s ∘ embed S
  have two : twoColor H univ c := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have simpleH : simple H := induced_simple G S hs
  have high (x) : (star H x).card≤3 :=
    (induced_degree G S x).trans ((BKWSectionSeven.degree_le_max G _).trans cap)
  by_cases small : min (shoreSet c false).card (shoreSet c true).card≤4
  · exact small_shore H simpleH c two (core_minimum G) high small
  have sum := shore_sum c
  have total := (size_le S).trans ord
  exact board H simpleH c two (core_minimum G) high (by omega) (by omega)

end MathPapers.Combinatorics.BKWCubicTenShores
