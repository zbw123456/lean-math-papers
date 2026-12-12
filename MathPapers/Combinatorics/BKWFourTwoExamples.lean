import MathPapers.Combinatorics.BKWFourTwo

namespace MathPapers.Combinatorics.BKWFourTwoExamples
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
set_option maxHeartbeats 3200000

def sample : Multi 8 18 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,7,7,7],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,2,3,1,0,0,1],by decide⟩

def side (x : Fin 8) := decide (4≤x.val)

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem profile : maxDegree sample=5 ∧ (shoreSet side false).card=4 ∧
    (hard sample side).card=3 ∧ (BKWFourBank.full sample side).card=3 ∧
    (saturatedRows sample side).card=2 ∧ (star sample 7).card=3 ∧
    (nbr sample univ 7).card=2 := by decide

theorem parallel : mixedChoosable sample 7 6 := by
  obtain ⟨d,width,num,_,sat,_,_⟩ := profile
  have h := BKWFourTwo.mixed sample side bipartite width num sat.le
  rwa [d] at h

theorem necessary_rows (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    3≤(saturatedRows G s).card := by
  by_contra! h
  exact bad (BKWFourTwo.mixed G s bp width num (by omega))

end MathPapers.Combinatorics.BKWFourTwoExamples
