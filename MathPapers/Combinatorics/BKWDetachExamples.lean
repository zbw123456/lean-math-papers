import MathPapers.Combinatorics.BKWDetachLeaf

namespace MathPapers.Combinatorics.BKWDetachExamples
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

def side (x : Fin 10) := decide (4≤x.val)

def cycle : Multi 10 24 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,3,3,3,0,7,1,8,2,9],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,0,1,2,4,5,6,7,1,8,2,9,0],by decide⟩

def bunch : Multi 10 20 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,0,7,1,8,3],
   #v[4,5,6,4,5,6,4,5,6,4,5,6,1,2,3,7,0,8,2,9],by decide⟩

theorem bipartite (G : Multi 10 m) (sep : ∀ i, side (G.first.get i)≠side (G.second.get i)) :
    twoColor G univ side := by
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem grouped : maxDegree cycle=6 ∧ (shoreSet side false).card=4 ∧ (hard cycle side).card=3 ∧
    (saturatedRows cycle side).card=4 ∧ (BKWFourBank.full cycle side).card=3 ∧
    ({7,8,9} : Nodes 10)⊆shoreSet side true ∧ Disjoint ({7,8,9} : Nodes 10) (hard cycle side) ∧
    (strip cycle {7,8,9}).Nonempty := by
  decide

theorem cycle_case : mixedChoosable cycle 8 7 := by
  obtain ⟨d,width,num,_,_,side',easy,ne⟩ := grouped
  have bal : balanced cycle {7,8,9} := by unfold BKWDetach.balanced; decide +kernel
  have h := BKWDetach.mixed cycle side (bipartite cycle (by decide)) width num {7,8,9} side' easy ne bal
  rwa [d] at h

theorem parallel : maxDegree bunch=5 ∧ (shoreSet side false).card=4 ∧ (hard bunch side).card=3 ∧
    (saturatedRows bunch side).card=4 ∧ (BKWFourBank.full bunch side).card=3 ∧
    7∈shoreSet side true ∧ (star bunch 7).card=2 ∧
    ∀ e, incident bunch 7 e → incident bunch 0 e := by decide

theorem bundle_case : mixedChoosable bunch 7 6 := by
  obtain ⟨d,width,num,_,_,sy,_,only⟩ := parallel
  have h := BKWDetachLeaf.leaf bunch side (bipartite bunch (by decide)) width num 0 7 sy
    ⟨15,.inl ⟨rfl,rfl⟩⟩ only
  rwa [d] at h

end MathPapers.Combinatorics.BKWDetachExamples
