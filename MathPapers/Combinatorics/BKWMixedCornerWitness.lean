import MathPapers.Combinatorics.BKWMixedCornerLocal

namespace MathPapers.Combinatorics.BKWMixedCornerWitness
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainRoom BKWMixedCornerRoom BKWMixedCornerBlock BKWMixedCornerLocal

def graph : Multi 6 6 :=
  ⟨#v[0,0,1,2,2,0],#v[1,1,2,3,4,5],by decide⟩

def L : Item 6 6 → List ℕ :=
  Sum.elim (fun _ => [1,2,3,4,5]) (fun i => if i=2 then [1,2,4,5] else
    if i=5 then [1,2,3,5] else [1,2,3,4])

def w : Table 6 6 ℕ :=
  (#v[none,none,some 5,some 4,some 4,some 4],#v[none,none,none,some 1,some 2,some 5])

def full : Table 6 6 ℕ :=
  (#v[some 5,some 2,some 5,some 4,some 4,some 4],#v[some 1,some 3,some 4,some 1,some 2,some 2])

theorem inputs : maxDegree graph = 3 ∧ Bip graph ∧ Corner graph 0 1 2 2 ∧ Supply L := by
  refine ⟨by decide,⟨fun i => decide (i=0 ∨ i=2),by unfold twoColor; decide⟩,?_,?_⟩
  · unfold Corner; decide
  · unfold Supply; decide

set_option maxHeartbeats 800000 in
theorem partial_ok : valid graph L (zone graph 0 1 2)ᶜ w := by
  unfold valid
  decide

theorem locked : ¬ Local graph (zone graph 0 1 2) (palette graph (zone graph 0 1 2) L w) := by
  apply (obstruction graph inputs.1.le inputs.2.2.1 L inputs.2.2.2 w).mpr
  refine ⟨by decide,4,?_⟩
  decide

set_option maxHeartbeats 800000 in
theorem complete_ok : valid graph L univ full := by
  unfold valid
  decide

end MathPapers.Combinatorics.BKWMixedCornerWitness
