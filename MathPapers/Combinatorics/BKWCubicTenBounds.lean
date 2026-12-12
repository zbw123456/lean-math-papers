import MathPapers.Combinatorics.BKWTenMissingCycle
import MathPapers.Combinatorics.BKWTenMissingSplit
import MathPapers.Combinatorics.BKWCubicTenOrdinary

/-! Mixed list budgets and the ordinary total chromatic numbers of the
two ten-vertex cubic equibipartite boards. The ten-cycle complement
also has uniform list total chromatic number exactly five. -/
namespace MathPapers.Combinatorics.BKWCubicTenBounds
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice
open CGMNReplacementBounds BKWCubicTenHosts BKWSectionSevenQuestions

theorem mixed (h : Bool) : mixedChoosable (graph h) 5 4 := by
  cases h
  · exact BKWTenMissingCycle.lists
  · exact BKWTenMissingSplit.lists

theorem cycle_list_exact : IsLeast {k | totalChoosable (graph false) k} 5 := by
  constructor
  · intro V E hv he
    exact mixed false V E hv (fun e => (by decide : 4≤5).trans (he e))
  · intro k hk
    exact BKWCubicTenOrdinary.cycle_exact.2 (BKWForestBundles.ordinary_of_lists _ hk)

theorem split_list_bounds : totalChoosable (graph true) 5 ∧
    ∀ k, totalChoosable (graph true) k → 4≤k := by
  refine ⟨fun V E hv he => mixed true V E hv (fun e => (by decide : 4≤5).trans (he e)),?_⟩
  intro k hk
  exact BKWCubicTenOrdinary.split_exact.2 (BKWForestBundles.ordinary_of_lists _ hk)

end MathPapers.Combinatorics.BKWCubicTenBounds
