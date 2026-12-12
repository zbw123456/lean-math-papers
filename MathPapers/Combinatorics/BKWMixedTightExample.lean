import MathPapers.Combinatorics.BKWMixedTightResult

namespace MathPapers.Combinatorics.BKWMixedTightExample
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightFinish BKWSectionSevenQuestions

def graph : Multi 8 12 :=
  ⟨#v[0,0,2,2,0,1,2,3,4,5,6,7],#v[1,1,3,3,4,5,6,7,5,6,7,4],by decide⟩

def side (i : Fin 8) := decide (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6)

set_option maxHeartbeats 1600000 in
theorem layout : ∀ a c, a ≠ c → mult graph a c = 2 →
    ∀ v, linked graph a v → c ≠ v → v.val = a.val + 4 := by decide

set_option maxHeartbeats 1600000 in
theorem thin : ∀ a : Fin 8, 4 ≤ a.val → d graph a = 3 ∧ ∀ u, a ≠ u → mult graph a u ≤ 1 :=
  by decide

theorem coordinate {a c v t} (k : Corner graph c a v t) : v.val = a.val + 4 :=
  layout a c (corner_ne graph k) k.2.1 v (center_link graph k) k.2.2.1

set_option maxHeartbeats 1600000 in
theorem valid_setting : Setting graph side := by
  refine ⟨by unfold twoColor; decide,by decide,by unfold minTwo; decide,?_,?_⟩
  · intro a c v t k
    apply thin
    have := coordinate k
    omega
  · intro a c u v z r s h
    have := coordinate h.1
    have := coordinate h.2.1
    exact h.2.2 (Fin.ext (by omega))

set_option maxHeartbeats 1600000 in
theorem exact_size : 4*(pairs graph side).card = 8 := by decide

theorem example_graph : mixedChoosable graph 5 4 := tight valid_setting exact_size

end MathPapers.Combinatorics.BKWMixedTightExample
