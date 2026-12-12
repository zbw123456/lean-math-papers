import MathPapers.Combinatorics.BKWFourFiveTransfer
import MathPapers.Combinatorics.BKWSmallComponents

/-! The mixed budgets of BKW Conjecture C on every simple bipartite graph
on at most nine vertices, and on arbitrary graphs with small core components. -/
namespace MathPapers.Combinatorics.BKWMixedNine
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder
variable {n m : ℕ}

theorem large_ordered (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n=9) (high : 4≤maxDegree G) (ordered : (shoreSet s false).card≤(shoreSet s true).card) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  have he' := fun e => (Nat.le_succ (maxDegree G)).trans (he e)
  by_cases thin : 2*(shoreSet s false).card≤maxDegree G+1
  · exact thin_shore G hs s bp thin V E hv he'
  have sum := shore_sum s
  by_cases small : (shoreSet s false).card≤3
  · exact BKWFourSubgraphs.three_five G s hs bp high (by omega) (by omega) V E hv he'
  have l : (shoreSet s false).card=4 := by omega
  have r : (shoreSet s true).card=5 := by omega
  by_cases four : maxDegree G=4
  · have result := BKWFourFiveTransfer.mixed G hs s bp four.le l r
    simp only [four] at hv he
    exact result V E hv he
  · apply single_rectangle G s hs bp _ V E hv he
    intro _
    change (shoreSet s false).card < maxDegree G ∧ (shoreSet s true).card ≤ maxDegree G
    omega

theorem nine (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤9) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases eight : n≤8
  · exact BKWCubicEight.eight G hs s bp eight
  by_cases high : 4≤maxDegree G
  · rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
    · exact large_ordered G hs s bp (by omega) high left
    · apply large_ordered G hs (fun x => !(s x)) (flip G bp) (by omega) high
      simpa [shoreSet] using right
  by_cases three : maxDegree G=3
  · simpa only [three] using BKWCubicNineOrder.subcubic G hs s bp three.le ord
  intro V E hv he
  exact small_degree G ⟨s,bp⟩ (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))

theorem components (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x, size (component G univ x) ≤ 9) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWComponentAssembly.mixed
  intro x V E hv he
  let S := component G univ x
  have cap := BKWSmallComponents.induced_cap G S
  apply nine (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) (ord x) V E
  · exact fun v => (Nat.add_le_add_right cap 2).trans (hv v)
  · exact fun e => (Nat.add_le_add_right cap 1).trans (he e)

theorem core_components (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x, size (component (BKWCoreTransfer.graph G) univ x) ≤ 9) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  have cap := BKWSmallComponents.induced_cap G S
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  apply components (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ord V E
  · exact fun v => (Nat.add_le_add_right cap 2).trans (hv v)
  · exact fun e => (Nat.add_le_add_right cap 1).trans (he e)

theorem necessary_component (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (failure : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    ∃ x, 9 < size (component (BKWCoreTransfer.graph G) univ x) := by
  by_contra! small
  exact failure (core_components G hs s bp small)

end MathPapers.Combinatorics.BKWMixedNine
