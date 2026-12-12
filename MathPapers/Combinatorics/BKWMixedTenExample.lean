import MathPapers.Combinatorics.BKWMixedTenResult

namespace MathPapers.Combinatorics.BKWMixedTenExample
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
open BKWBalancedOrder BKWMixedHoldArm BKWMixedTenShape
open BKWMixedTenBank BKWMixedTenTriple BKWMixedTenLeg BKWMixedTenAssign
  BKWMixedChainRoom BKWMixedCubePalette BKWSevenBatch
open BKWMixedTenMiddle
variable {L : Item n m → List ℕ} {v : Table n m ℕ} {U V : Finset ℕ} {c : Fin m → ℕ}
open BKWMixedTenPlan
open BKWMixedTenFree BKWMixedThetaGuard
open BKWMixedTenPalette BKWMixedThetaShared

open BKWMixedTenResult BKWSectionSevenQuestions

def gap : Multi 10 15 :=
  ⟨#v[0,0,0,1,4,5,7,8,4,4,5,5,6,6,6],#v[1,1,2,3,2,2,3,3,8,9,7,9,7,8,9],by decide⟩

def common : Multi 10 15 :=
  ⟨#v[0,0,0,1,4,7,2,4,4,5,5,5,6,6,6],#v[1,1,2,3,2,3,3,8,9,7,8,9,7,8,9],by decide⟩

def side (i : Fin 10) := decide (i = 1 ∨ i = 2 ∨ 7 ≤ i.val)

set_option maxHeartbeats 3000000 in
theorem data_gap : maxDegree gap = 3 ∧ twoColor gap univ side ∧
    (pairs gap side).card = 1 ∧ (∀ a, d gap a = 3) ∧ ¬ linked gap 2 3 := by
  unfold twoColor
  decide

set_option maxHeartbeats 3000000 in
theorem data_common : maxDegree common = 3 ∧ twoColor common univ side ∧
    (pairs common side).card = 1 ∧ (∀ a, d common a = 3) ∧ linked common 2 3 := by
  unfold twoColor
  decide

theorem gap_list : mixedChoosable gap 5 4 := by
  have t := eleven_or_fourteen gap ⟨side,data_gap.2.1⟩ data_gap.1.le (.inl (by decide))
  rw [data_gap.1] at t
  exact t

theorem shared_list : mixedChoosable common 5 4 := by
  have t := eleven_or_fourteen common ⟨side,data_common.2.1⟩ data_common.1.le (.inl (by decide))
  rw [data_common.1] at t
  exact t

end MathPapers.Combinatorics.BKWMixedTenExample
