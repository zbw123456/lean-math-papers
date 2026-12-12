import MathPapers.Combinatorics.BKWMixedCubeResult

namespace MathPapers.Combinatorics.BKWMixedCubeExample
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeResult BKWSectionSevenQuestions BKWBalancedOrder

def graph : Multi 8 12 :=
  ⟨#v[0,0,0,1,4,4,5,5,2,7,7,2],#v[1,1,4,5,2,7,3,6,6,3,6,3],by decide⟩

def side (i : Fin 8) := decide (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6)

set_option maxHeartbeats 1000000 in
theorem data : maxDegree graph = 3 ∧ twoColor graph univ side ∧
    (pairs graph side).card = 1 ∧ ∀ x, d graph x = 3 := by unfold twoColor; decide

theorem example_graph : mixedChoosable graph 5 4 := by
  have t := nine_or_thirteen graph ⟨side,data.2.1⟩ data.1.le (.inl (by decide))
  rw [data.1] at t
  exact t

def largeGraph : Multi 10 13 :=
  ⟨#v[0,0,0,1,4,4,5,5,2,7,7,9,8],#v[1,1,4,5,2,7,3,6,6,3,9,8,6],by decide⟩

def largeSide (i : Fin 10) := decide (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 9)

set_option maxHeartbeats 1000000 in
theorem thirteen : mixedChoosable largeGraph 5 4 := by
  have cap : maxDegree largeGraph = 3 := by decide
  have t := nine_or_thirteen largeGraph
    ⟨largeSide,by unfold twoColor; decide⟩ cap.le (Or.inr le_rfl)
  rw [cap] at t
  exact t

end MathPapers.Combinatorics.BKWMixedCubeExample
