import MathPapers.Combinatorics.BKWFourDisjointCases

namespace MathPapers.Combinatorics.BKWFourDisjointExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
set_option maxHeartbeats 3200000

def sample : Multi 8 20 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,7,7,7,7],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,0,2,1,3,0,0,1,1],by decide⟩

def side (x : Fin 8) := decide (4≤x.val)

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem profile : maxDegree sample=6 ∧ (shoreSet side false).card=4 ∧
    (hard sample side).card=3 ∧ (BKWFourBank.full sample side).card=2 ∧
    (saturatedRows sample side).card=2 ∧ 6∈hard sample side ∧ (star sample 6).card=4 := by decide

theorem parallel : mixedChoosable sample 8 7 := by
  obtain ⟨d,width,num,_,_,mem,deg⟩ := profile
  have h := mixed sample side bipartite width num (.inr ⟨6,mem,by omega⟩)
  rwa [d] at h

def vertices : Input 8 ℕ := Vector.ofFn fun i => (List.range 8).map (fun c => c+8*i.val)
def edges : Input 20 ℕ := Vector.replicate _ (List.range 7)

theorem apart_lists : ∃ t, totalLegal sample vertices edges t :=
  BKWFourDisjoint.local_lists sample side bipartite profile.2.1 profile.2.2.1 vertices edges
    (by decide) (by decide) (by unfold apart; decide)

end MathPapers.Combinatorics.BKWFourDisjointExamples
