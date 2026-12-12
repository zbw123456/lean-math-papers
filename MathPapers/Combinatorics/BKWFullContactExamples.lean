import MathPapers.Combinatorics.BKWFullContact

namespace MathPapers.Combinatorics.BKWFullContactExamples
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
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWTripleContactEmbed BKWTripleContactTwin BKWContactStarTree BKWContactStarFault
open BKWFullContactSingle
open BKWFullContactDisjoint
open BKWFullContactReserve
open BKWFullContactShared

def side (x : Fin 9) := decide (4≤x.val)

def sample : Multi 9 16 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,6,3,3,0,7,1,8],
   #v[4,5,6,4,5,6,4,5,6,2,4,5,7,3,8,3],by decide⟩

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem boundary : maxDegree sample=4 ∧ (shoreSet side false).card=4 ∧ (hard sample side).card=3 ∧
    (saturatedRows sample side).card=4 ∧ (BKWFourBank.full sample side).card=3 ∧
    (completeRows sample side).card=3 ∧
    (∑ x ∈ shoreSet side false, (nbr sample (hard sample side) x).card)=11 := by decide

theorem applied : mixedChoosable sample 6 5 := by
  obtain ⟨d,width,num,_,_,_,cap⟩ := boundary
  have h := BKWFullContact.mixed sample side bipartite width num (.inr cap.le)
  rwa [d] at h

end MathPapers.Combinatorics.BKWFullContactExamples
