import MathPapers.Combinatorics.BKWMixedChainReduction

namespace MathPapers.Combinatorics.BKWMixedChainExamples
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainTransfer BKWSectionSevenQuestions BKWNineRestriction BKWCrownEdgeRows

def path : Multi 4 5 := ⟨#v[0,0,1,2,2],#v[1,1,2,3,3],by decide⟩

def cycle : Multi 4 6 := ⟨#v[0,0,1,2,2,3],#v[1,1,2,3,3,0],by decide⟩

theorem path_case : Bridge path 0 1 3 2 2 ∧ ¬ linked path 0 3 := by
  unfold Bridge Corner
  decide

theorem cycle_case : Bridge cycle 0 1 3 2 2 ∧ linked cycle 0 3 := by
  unfold Bridge Corner
  decide

theorem short (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v e} (c : Bridge G x y u v e) (len : m ≤ 7) : mixedChoosable G 5 4 := by
  apply transfer G cap bp c
  let A := edges (area G x y u v e)ᶜ
  have sz : size A + 5 = m := remaining G c
  have bound : maxDegree (select G A) ≤ 2 := by
    apply Finset.sup_le
    intro i _
    have q := card_le_univ (BKWCut.star (select G A) i)
    rw [Fintype.card_fin] at q
    omega
  exact small _ (bip_select G bp A) bound (bound.trans (by decide : 2 ≤ 3))

theorem open_end : mixedChoosable path 5 4 :=
  short path (by decide) ⟨fun i => decide (i.val%2=0), by unfold twoColor; decide⟩
    path_case.1 (by decide)

theorem closed_end : mixedChoosable cycle 5 4 :=
  short cycle (by decide) ⟨fun i => decide (i.val%2=0), by unfold twoColor; decide⟩
    cycle_case.1 (by decide)

end MathPapers.Combinatorics.BKWMixedChainExamples
