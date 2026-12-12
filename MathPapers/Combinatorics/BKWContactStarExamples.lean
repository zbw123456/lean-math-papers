import MathPapers.Combinatorics.BKWContactStar

namespace MathPapers.Combinatorics.BKWContactStarExamples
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
open BKWThreeFullPairs
open BKWContactStarWing
open BKWContactStarSplit
open BKWContactStarTree
open BKWContactStarFault
open BKWContactStarIntersect
open BKWContactStarMatch

def side (x : Fin 9) := decide (4≤x.val)

def split : Multi 9 16 :=
  ⟨#v[0,1,2,3,0,5,1,5,2,6,3,6,0,7,1,8],
   #v[4,4,4,4,5,0,5,1,6,2,6,3,7,2,8,3],by decide⟩

def triangle : Multi 9 16 :=
  ⟨#v[0,4,1,2,0,5,1,3,2,6,3,6,0,7,1,8],
   #v[4,0,4,4,5,1,5,5,6,2,6,3,7,2,8,3],by decide⟩

theorem bipartite (G : Multi 9 16) (sep : ∀ i, side (G.first.get i)≠side (G.second.get i)) :
    twoColor G univ side := by
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

def boundary (G : Multi 9 16) :=
  maxDegree G=4 ∧ (shoreSet side false).card=4 ∧ (hard G side).card=3 ∧
    (saturatedRows G side).card=4 ∧ (BKWFourBank.full G side).card=3 ∧
    ∀ x∈shoreSet side false, (nbr G (hard G side) x).card=2

theorem sample (G : Multi 9 16) (bp : twoColor G univ side) (h : boundary G) :
    mixedChoosable G 6 5 := by
  obtain ⟨d,width,num,_,_,each⟩ := h
  have yes := BKWContactStar.mixed G side bp width num (.inl (fun x hx => (each x hx).le))
  rwa [d] at yes

theorem split_case : mixedChoosable split 6 5 :=
  sample split (bipartite split (by decide)) (by unfold boundary; decide)

theorem triangle_case : mixedChoosable triangle 6 5 :=
  sample triangle (bipartite triangle (by decide)) (by unfold boundary; decide)

end MathPapers.Combinatorics.BKWContactStarExamples
