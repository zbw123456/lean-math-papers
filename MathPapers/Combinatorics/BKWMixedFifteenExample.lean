import MathPapers.Combinatorics.BKWMixedFifteenResult

namespace MathPapers.Combinatorics.BKWMixedFifteenExample
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
  BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
  BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse BKWBalancedOrder
variable {n m : ℕ} {G : Multi n m} {b : Fin n → Bool}


open BKWMixedFifteenResult BKWSectionSevenQuestions

def graph : Multi 12 15 :=
  ⟨#v[0,1,2,0,0,1,1,2,2,3,3,4,4,5,5],#v[6,7,8,9,10,10,11,11,9,6,7,7,8,8,6],by decide⟩

def side (i : Fin 12) := decide (6 ≤ i.val)

set_option maxHeartbeats 3000000 in
theorem data : maxDegree graph = 3 ∧ twoColor graph univ side ∧
    (shoreSet side false).card = 6 ∧ (shoreSet side true).card = 6 ∧
    (lows graph).card = 6 ∧ (rows graph (lows graph)ᶜ).card = 3 := by
  unfold twoColor
  decide

theorem fifteen : mixedChoosable graph 5 4 := by
  have t := eleven_or_fifteen graph ⟨side,data.2.1⟩ data.1.le (.inr (by decide))
  rw [data.1] at t
  exact t

theorem three : mixedChoosable graph 5 3 := by
  apply BKWMixedFifteenPaint.uniform data.2.1 data.1.le
  apply BKWMixedFifteenPaint.few_rows
  rw [data.2.2.2.2.2]
  decide

end MathPapers.Combinatorics.BKWMixedFifteenExample
