import MathPapers.Combinatorics.BKWCubicHostCover
import MathPapers.Combinatorics.BKWCubicSmallOrder
import MathPapers.Combinatorics.BKWFourSubgraphs

/-! The mixed budgets of BKW Conjecture C hold for every simple bipartite graph on at most eight vertices. -/
namespace MathPapers.Combinatorics.BKWCubicEight
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder
variable {n m : ℕ}

theorem subcubic (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G ≤ 3) (ord : n ≤ 8) : mixedChoosable G 5 4 := by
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
  exact BKWCubicHostCover.four_four H simpH side bi (core_minimum G) hi (by omega) (by omega)

theorem eight (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n ≤ 8) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases large : 4 ≤ maxDegree G
  · exact BKWFourSubgraphs.eight_vertices G s hs bp large ord
  by_cases three : maxDegree G = 3
  · simpa only [three] using subcubic G hs s bp three.le ord
  intro V E hv he
  exact small_degree G ⟨s,bp⟩ (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))

theorem small_core (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : size (core G) ≤ 8) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  let H := induced G S
  let side := s ∘ embed S
  have bi : twoColor H univ side := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have cap : maxDegree H ≤ maxDegree G := by
    apply Finset.sup_le
    exact fun x _ => (induced_degree G S x).trans (BKWSectionSeven.degree_le_max G _)
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  exact eight H (induced_simple G S hs) side bi ord V E
    (fun x => (Nat.add_le_add_right cap 2).trans (hv x)) (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem cube_exact : IsLeast {k | BKWSevenChoice.totalChoosable BKWCubicCube.graph k} 4 := by
  refine ⟨BKWCubicCube.lists,fun k h => ?_⟩
  have deg : maxDegree BKWCubicCube.graph=3 := by decide
  simpa only [deg] using BKWSevenChoice.total_lower BKWCubicCube.graph (by omega) h

end MathPapers.Combinatorics.BKWCubicEight
