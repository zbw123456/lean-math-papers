import MathPapers.Combinatorics.BKWFourMixed

namespace MathPapers.Combinatorics.BKWFourMixedExamples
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
set_option maxHeartbeats 3200000

def first : Multi 9 19 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,7,7,7,8,8],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,0,1,0,1,2,2,3],by decide⟩

def second : Multi 9 19 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,4,5,6,6,7,7,8,8],
   #v[4,5,6,4,5,6,4,5,6,4,5,3,0,1,2,0,1,2,3],by decide⟩

def side (x : Fin 9) := decide (4≤x.val)

theorem bipartite (G : Multi 9 19) (sep : ∀ i, side (G.first.get i)≠side (G.second.get i)) :
    twoColor G univ side := by
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem col : maxDegree first=5 ∧ (shoreSet side false).card=4 ∧ (hard first side).card=3 ∧
    (saturatedRows first side).card=3 ∧ (BKWFourBank.full first side).card=2 ∧
    3∈unsat first side ∧ 6∈hard first side ∧ (star first 6).card=4 := by decide

theorem missed : maxDegree second=5 ∧ (shoreSet side false).card=4 ∧ (hard second side).card=3 ∧
    (saturatedRows second side).card=3 ∧ (BKWFourBank.full second side).card=3 ∧
    3∈unsat second side ∧ (nbr second (hard second side) 3).card=2 := by decide

theorem first_case : mixedChoosable first 7 6 := by
  obtain ⟨d,width,num,_,_,hx,ht,deg⟩ := col
  have h := BKWFourMixed.mixed first side (bipartite first (by decide)) width num 3 hx
    (.inl ⟨6,ht,by omega⟩)
  rwa [d] at h

theorem second_case : mixedChoosable second 7 6 := by
  obtain ⟨d,width,num,_,_,hx,few⟩ := missed
  have h := BKWFourMixed.mixed second side (bipartite second (by decide)) width num 3 hx
    (.inr (.inl few.le))
  rwa [d] at h

end MathPapers.Combinatorics.BKWFourMixedExamples
