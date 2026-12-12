import MathPapers.Combinatorics.BKWSparseTail

namespace MathPapers.Combinatorics.BKWSparseTailExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenBlock BKWBipartitePart
open BKWNineRestriction BKWCoreTransfer BKWCoreInduced BKWRectangleSubgraphs
open BKWSevenChoice BKWCrownEdgeRows BKWCrownEdgeFill
open BKWThreeBankVolume
open BKWDetachPoints
open BKWDetachEdges
open BKWDetachSelect
open BKWFourDisjointProfile BKWFourTwoOverlap
open BKWDetachProfile BKWFourBankLists BKWFourDisjointShared
open BKWDetach
open BKWFourBankGap BKWFourDisjointCases
open BKWSparseTailWitness
open BKWSparseTailCharges
open BKWSparseTailVolume
open BKWSparseTailLower
open BKWSparseTailSmall

def side {k : ℕ} (x : Fin k) := decide (4≤x.val)

def cubic : Multi 9 12 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3],
   #v[4,5,6,4,5,7,5,6,7,4,6,8],by decide⟩

def spread : Multi 13 44 :=
  ⟨#v[4,0,4,0,5,0,6,0,1,4,1,5,1,5,1,6,4,2,4,2,5,6,2,6,3,4,5,3,5,3,6,3,0,7,0,8,0,9,1,10,1,11,2,12],
   #v[0,4,0,5,0,5,0,6,4,1,4,1,5,1,6,1,2,4,2,5,2,2,6,2,4,3,3,5,3,6,3,6,7,1,8,2,9,3,10,2,11,3,12,3],by decide⟩

theorem bipartite (G : Multi n m) (sep : ∀ i, side (G.first.get i)≠side (G.second.get i)) :
    twoColor G univ side := by
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem small : maxDegree cubic=3 ∧ (shoreSet (@side 9) false).card=4 ∧
    (hard cubic side).card=3 ∧ (tailSet cubic side).card=2 ∧
    (saturatedRows cubic side).card=4 := by decide

theorem cubic_case : mixedChoosable cubic 5 4 := by
  obtain ⟨d,width,num,_⟩ := small
  have h := BKWSparseTail.mixed cubic side (bipartite cubic (by decide)) width num (.inl d.le)
  rwa [d] at h

theorem large : maxDegree spread=11 ∧ (shoreSet (@side 13) false).card=4 ∧
    (hard spread side).card=3 ∧ (tailSet spread side).card=6 ∧
    (saturatedRows spread side).card=4 := by decide +kernel

theorem wide_case : mixedChoosable spread 13 12 := by
  obtain ⟨d,width,num,k,_⟩ := large
  have h := BKWSparseTail.mixed spread side (bipartite spread (by decide)) width num
    (.inr (.inr (.inr (by rw [d,k]; decide))))
  rwa [d] at h

end MathPapers.Combinatorics.BKWSparseTailExamples
