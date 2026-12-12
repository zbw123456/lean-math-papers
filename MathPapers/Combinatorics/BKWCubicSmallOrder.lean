import MathPapers.Combinatorics.BKWCubicThreeFour
import MathPapers.Combinatorics.BKWBalancedOrder
import MathPapers.Combinatorics.BKWCoreCircuits

/-! Reduction to the actual 2-core; every subcubic simple bipartite graph on at most seven vertices. -/
namespace MathPapers.Combinatorics.BKWCubicSmallOrder
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder BKWBalancedSubgraphs
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets
variable {n m : ℕ}

theorem induced_simple (G : Multi n m) (S : Nodes n) (hs : simple G) : simple (induced G S) := by
  intro e f eq
  apply (embed (rows G S)).injective
  apply hs
  have mapped := congrArg (Sym2.map (embed S)) eq
  simpa only [Sym2.map_pair_eq,first_end,second_end] using mapped

theorem core_minimum (G : Multi n m) (x) : 2 ≤ (star (BKWCoreTransfer.graph G) x).card := by
  have bound := (core_greatest G).1 (embed _ x) (BKWNineRestriction.member _ x)
  rw [←neighbors_size G (core G) x] at bound
  exact bound.trans (neighbor_degree _ univ _)

theorem degree_both (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2 ≤ (star G x).card) (cap : ∀ x, (star G x).card ≤ 3) (b : Bool) :
    2*(shoreSet s b).card ≤ 3*(shoreSet s (!b)).card := by
  calc
    _ = ∑ _ ∈ shoreSet s b, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ shoreSet s b, (star G v).card := sum_le_sum (fun x _ => low x)
    _ = ∑ v ∈ shoreSet s (!b), (star G v).card := (BKWCubicShores.shore_degree_sum G s bp b).trans (BKWCubicShores.shore_degree_sum G s bp (!b)).symm
    _ ≤ ∑ _ ∈ shoreSet s (!b), 3 := sum_le_sum (fun x _ => cap x)
    _ = _ := by simp [Nat.mul_comm]

theorem unbalanced (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2 ≤ (star G x).card) (cap : ∀ x, (star G x).card ≤ 3)
    (small : min (shoreSet s false).card (shoreSet s true).card ≤ 3) : mixedChoosable G 5 4 := by
  have l := degree_both G s bp low cap false
  have r := degree_both G s bp low cap true
  simp only [Bool.not_false,Bool.not_true] at l r
  by_cases fits : (shoreSet s false).card ≤ 3 ∧ (shoreSet s true).card ≤ 3
  · apply three_components G s hs bp
    intro x _
    have sub (b) : part G s x b ⊆ shoreSet s b := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    exact ⟨(card_le_card (sub false)).trans fits.1,(card_le_card (sub true)).trans fits.2⟩
  intro V E hv he
  rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
  · apply BKWCubicThreeFour.mixed G s bp low cap (by omega) (by omega) V E hv
    exact fun e => (by decide : 3≤4).trans (he e)
  · apply BKWCubicThreeFour.mixed G (fun x => !(s x)) (flip G bp) low cap _ _ V E hv (fun e => (by decide : 3≤4).trans (he e))
    · simpa [shoreSet] using (show (shoreSet s true).card = 3 by omega)
    · simpa [shoreSet] using (show (shoreSet s false).card = 4 by omega)

theorem seven (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G ≤ 3) (size : n ≤ 7) : mixedChoosable G 5 4 := by
  apply BKWCoreTransfer.lift_mixed G (D:=3) cap
  let S := core G
  let side := s ∘ embed S
  have short : BKWNineRestriction.size S ≤ n := by
    exact BKWNineRestriction.size_le S
  apply unbalanced _ (induced_simple G S hs) side (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) (core_minimum G)
    (fun x => (induced_degree G S x).trans ((BKWSectionSeven.degree_le_max G _).trans cap))
  have sum := shore_sum side
  omega

end MathPapers.Combinatorics.BKWCubicSmallOrder
