import MathPapers.Combinatorics.BKWThreeFull

namespace MathPapers.Combinatorics.BKWThreeFullExamples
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

def sample : Multi 9 19 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,7,7,8,8],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,0,1,2,0,1,2,3],by decide⟩

def side (x : Fin 9) := decide (4≤x.val)

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem boundary : maxDegree sample=5 ∧ (shoreSet side false).card=4 ∧ (hard sample side).card=3 ∧
    (saturatedRows sample side).card=3 ∧ (BKWFourBank.full sample side).card=3 ∧
    3∈unsat sample side ∧ (star sample 3).card=4 ∧ (nbr sample (hard sample side) 3).card=3 := by decide

theorem applied : mixedChoosable sample 7 6 := by
  obtain ⟨d,width,num,_,_,hx,_⟩ := boundary
  have h := BKWThreeFull.mixed sample side bipartite width num 3 hx
  rwa [d] at h

end MathPapers.Combinatorics.BKWThreeFullExamples
