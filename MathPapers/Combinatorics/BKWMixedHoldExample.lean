import MathPapers.Combinatorics.BKWMixedHoldResult

namespace MathPapers.Combinatorics.BKWMixedHoldExample
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}

open BKWMixedHoldResult BKWSectionSevenQuestions
def graph : Multi 10 14 :=
  ⟨#v[0,0,0,1,4,4,5,5,2,7,7,9,8,2],#v[1,1,4,5,2,7,3,6,6,3,9,8,6,9],by decide⟩

def side (i : Fin 10) := decide (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 9)

set_option maxHeartbeats 2000000 in
theorem data : maxDegree graph = 3 ∧ twoColor graph univ side ∧
    (pairs graph side).card = 1 := by unfold twoColor; decide

theorem example_graph : mixedChoosable graph 5 4 := by
  have t := nine_or_fourteen graph ⟨side,data.2.1⟩ data.1.le (.inr (by decide))
  rw [data.1] at t
  exact t

end MathPapers.Combinatorics.BKWMixedHoldExample
