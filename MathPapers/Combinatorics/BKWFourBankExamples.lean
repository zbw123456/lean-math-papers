import MathPapers.Combinatorics.BKWFourBank

namespace MathPapers.Combinatorics.BKWFourBankExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankGap BKWFourBankBarrier BKWFourBank
set_option maxHeartbeats 3200000

def sample : Multi 8 24 :=
  ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,5,4,5,4,5,4,5],
   #v[4,5,6,7,4,5,6,7,4,5,6,7,4,5,6,7,0,0,1,1,2,2,3,3],by decide⟩

def side (x : Fin 8) := decide (4≤x.val)

theorem bipartite {k} (G : Multi 8 k) (sep : ∀ i, side (G.first.get i)≠side (G.second.get i)) :
    twoColor G univ side := by
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem profile : maxDegree sample=8 ∧ (hard sample side).card=2 ∧
    (full sample side).card=2 ∧ (shoreSet side false).card=4 := by decide

theorem parallel : mixedChoosable sample 10 9 := by
  have h := mixed sample side (bipartite sample (by decide)) profile.2.2.2.le
    (.inr (.inl profile.2.1.le))
  rwa [profile.1] at h

def square : Multi 8 16 :=
  ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],
   #v[4,5,6,7,4,5,6,7,4,5,6,7,4,5,6,7],by decide⟩

def vertices : Input 8 ℕ := Vector.replicate _ [0,1,2,3,4,5]
def edges : Input 16 ℕ := Vector.replicate _ [0,1,2,3,4]

theorem blocked : (tight square side vertices).card=4 ∧
    (constrained square side vertices edges).card=16 ∧
    (tight square side vertices).biUnion (BKWFourBankHall.exits square vertices edges)=∅ := by decide

theorem insufficient : ¬gap square vertices edges (tight square side vertices) (allowance square side) := by
  intro h
  have b := h univ
  rw [card_univ,Fintype.card_coe,blocked.1] at b
  have eq : (univ.biUnion fun y : ↥(tight square side vertices) =>
      BKWFourBankHall.exits square vertices edges y.val)=∅ := by
    apply subset_empty.mp
    intro x hx
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
    have mem : x∈(tight square side vertices).biUnion (BKWFourBankHall.exits square vertices edges) :=
      mem_biUnion.mpr ⟨y.val,y.property,hy⟩
    rwa [blocked.2.2] at mem
  rw [eq,card_empty] at b
  unfold allowance at b
  split at b <;> omega

theorem still_possible : ∃ t, totalLegal square vertices edges t :=
  BKWThreeBankCommon.common square side (bipartite square (by decide)) vertices edges
    (by decide) (by decide) 0 (by decide)

end MathPapers.Combinatorics.BKWFourBankExamples
