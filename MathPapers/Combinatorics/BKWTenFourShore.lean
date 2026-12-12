import MathPapers.Combinatorics.BKWTenFourColumns

/-! No bound on the larger shore is needed. In a simple bipartite graph
of maximum degree at most four, a two-core with at least ten vertices
and at most four rows has exactly four rows and six to eight columns. -/
namespace MathPapers.Combinatorics.BKWTenFourShore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWRectangleSubgraphs BKWShannon BKWCoreSets
open BKWCubicSmallOrder BKWCoreInduced BKWNineRestriction BKWCoreCircuits BKWTenFourColumns
variable {n m : ℕ}

theorem narrow (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤4) (cap : maxDegree G≤4) : mixedChoosable G 6 5 := by
  apply BKWCoreTransfer.lift_mixed G (D:=4) cap
  let S := core G
  let side := s ∘ embed S
  let H := induced G S
  have bi : twoColor H univ side := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have simpH : simple H := induced_simple G S hs
  have deg : maxDegree H ≤ 4 := (BKWSmallComponents.induced_cap G S).trans cap
  by_cases small : size S ≤ 9
  · intro V E hv he
    exact BKWMixedNine.nine H simpH side bi small V E
      (fun x => (Nat.add_le_add_right deg 2).trans (hv x))
      (fun i => (Nat.add_le_add_right deg 1).trans (he i))
  have sub : (shoreSet side false).map (embed S) ⊆ shoreSet s false := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound := (card_le_card sub).trans width
  rw [card_map] at bound
  have hi (x) : (star H x).card ≤ 4 := (BKWSectionSeven.degree_le_max H x).trans deg
  have lo (x) (_ : x∈shoreSet side true) : 2 ≤ (star H x).card :=
    core_minimum G x
  have count := excess H side bi lo hi
  have sum := shore_sum side
  exact BKWTenFourColumns.minimum H simpH side bi (by omega) (by omega) lo hi

theorem degree_four (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : min (shoreSet s false).card (shoreSet s true).card ≤ 4) (deg : maxDegree G = 4) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) := by
  rw [deg]
  rcases min_le_iff.mp width with h|h
  · exact narrow G hs s bp h deg.le
  · apply narrow G hs (fun x => !(s x)) (BKWBalancedOrder.flip G bp) _ deg.le
    simpa [shoreSet] using h

end MathPapers.Combinatorics.BKWTenFourShore
