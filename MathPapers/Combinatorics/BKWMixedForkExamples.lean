import MathPapers.Combinatorics.BKWMixedForkReduction

namespace MathPapers.Combinatorics.BKWMixedForkExamples
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedForkShape BKWMixedForkTransfer BKWCrownEdgeRows BKWSectionSevenQuestions
  BKWNineRestriction

def graph : Multi 6 7 :=
  ⟨#v[0,0,2,2,1,3,4],#v[1,1,3,3,4,4,5],by decide⟩

theorem data : Fork graph 0 1 2 3 4 4 5 ∧ maxDegree graph = 3 ∧ d graph 4 = 3 ∧ Bip graph := by
  refine ⟨?_,by decide,by decide,fun i => decide (i.val%2=0),by unfold twoColor; decide⟩
  unfold Fork Corner
  decide

theorem short (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) (smallRows : m ≤ 8) :
    mixedChoosable G 5 4 := by
  apply transfer G cap bp h
  let A := edges (block G x y u v z e f)ᶜ
  have sz : size A + 6 = m := remaining G cap bp h
  have bound : maxDegree (select G A) ≤ 2 := by
    apply Finset.sup_le
    intro i _
    have q := card_le_univ (BKWCut.star (select G A) i)
    rw [Fintype.card_fin] at q
    omega
  exact small _ (BKWMixedChainTransfer.bip_select G bp A) bound (bound.trans (by decide : 2 ≤ 3))

theorem example_graph : mixedChoosable graph 5 4 := short graph data.2.1.le data.2.2.2 data.1 (by decide)

end MathPapers.Combinatorics.BKWMixedForkExamples
