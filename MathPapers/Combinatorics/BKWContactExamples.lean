import MathPapers.Combinatorics.BKWContact

namespace MathPapers.Combinatorics.BKWContactExamples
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
open BKWContactLast
open BKWContactClean

def side (x : Fin 9) := decide (4≤x.val)

def sample : Multi 9 16 :=
  ⟨#v[0,1,3,4,0,1,2,5,0,1,2,6,0,7,1,8],
   #v[4,4,4,3,5,5,5,2,6,6,6,2,7,3,8,3],by decide⟩

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem boundary : maxDegree sample=4 ∧ (shoreSet side false).card=4 ∧ (hard sample side).card=3 ∧
    (saturatedRows sample side).card=4 ∧ (BKWFourBank.full sample side).card=3 ∧
    3∈shoreSet side false ∧ (nbr sample (hard sample side) 3).card=1 ∧
    (BKWSparseTailWitness.tailSet sample side).card=2 := by decide

theorem applied : mixedChoosable sample 6 5 := by
  obtain ⟨d,width,num,_,_,hx,low,_⟩ := boundary
  have h := BKWContact.mixed sample side bipartite width num 3 hx low.le
  rwa [d] at h

end MathPapers.Combinatorics.BKWContactExamples
