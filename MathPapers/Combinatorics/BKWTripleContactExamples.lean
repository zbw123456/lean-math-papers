import MathPapers.Combinatorics.BKWTripleContact

namespace MathPapers.Combinatorics.BKWTripleContactExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap
open BKWTripleContactCross
open BKWTripleContactRows
open BKWTripleContactFlags
open BKWTripleContactColumn BKWThreeFullGrid
open BKWTripleContactTwo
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
open BKWTripleContactEmbed
open BKWTripleContactTwin

def side (x : Fin 9) := decide (4≤x.val)

def sample : Multi 9 16 :=
  ⟨#v[0,0,0,1,1,1,2,2,5,3,3,6,0,7,1,8],
   #v[4,5,6,4,5,6,4,5,2,4,6,3,7,2,8,3],by decide⟩

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem boundary : maxDegree sample=4 ∧ (shoreSet side false).card=4 ∧ (hard sample side).card=3 ∧
    (saturatedRows sample side).card=4 ∧ (BKWFourBank.full sample side).card=3 ∧
    (completeRows sample side).card=2 ∧
    (∑ x ∈ shoreSet side false, (nbr sample (hard sample side) x).card)=10 := by decide

theorem applied : mixedChoosable sample 6 5 := by
  obtain ⟨d,width,num,_,_,cap,_⟩ := boundary
  have h := BKWTripleContact.mixed sample side bipartite width num (.inl cap.le)
  rwa [d] at h

end MathPapers.Combinatorics.BKWTripleContactExamples
