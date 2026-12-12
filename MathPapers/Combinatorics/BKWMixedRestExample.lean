import MathPapers.Combinatorics.BKWMixedRestResult

namespace MathPapers.Combinatorics.BKWMixedRestExample
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestResult BKWSectionSevenQuestions BKWBalancedOrder

def graph : Multi 8 11 :=
  ⟨#v[0,0,0,1,4,4,5,5,2,7,7],#v[1,1,4,5,2,7,3,6,6,3,6],by decide⟩

def side (i : Fin 8) := decide (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6)

set_option maxHeartbeats 800000 in
theorem data : maxDegree graph = 3 ∧ twoColor graph univ side ∧
    (shoreSet side false).card = 4 ∧ (shoreSet side true).card = 4 ∧
    (pairs graph side).card = 1 ∧ lows graph = {2,3} ∧ ¬ linked graph 2 3 := by
  unfold twoColor
  decide

theorem example_graph : mixedChoosable graph 5 4 := by
  have t := at_most_eleven graph ⟨side,data.2.1⟩ data.1.le le_rfl
  rw [data.1] at t
  exact t

end MathPapers.Combinatorics.BKWMixedRestExample
