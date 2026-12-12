import MathPapers.Combinatorics.BKWSparseTailSmall

namespace MathPapers.Combinatorics.BKWSparseTail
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

def excluded (G : Multi n m) (s : Fin n → Bool) :=
  maxDegree G≤3 ∨ (tailSet G s).card≤1 ∨
    4≤(doubles G s).card ∨ 8*maxDegree G+11<(tailSet G s).card^2+14*(tailSet G s).card

theorem profile (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    4≤maxDegree G ∧ 2≤(tailSet G s).card ∧
    (tailSet G s).card^2+14*(tailSet G s).card≤8*maxDegree G+11 ∧
    maxDegree G≤(∑ y ∈ tailSet G s, (star G y).card) ∧
    (∑ y ∈ tailSet G s, (star G y).card)≤maxDegree G+1 ∧
    (∀ y∈tailSet G s, 2≤(star G y).card ∧ (star G y).card<maxDegree G) ∧
    (∀ x∈shoreSet s false, (star G x).card=maxDegree G) := by
  obtain ⟨lo,cap⟩ := number G s bp V E hv he bad width num
  exact ⟨BKWSparseTailSmall.degree G s bp V E hv he bad width num,lo,cap,
    lower G s bp V E hv he bad width num,upper G s bp V E hv he bad width num,
    BKWSparseTailLower.range G s bp V E hv he bad width num,
    row_full G s bp V E hv he bad width num⟩

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (cut : excluded G s) : ∃ t, totalLegal G V E t := by
  by_contra bad
  obtain ⟨deg,lo,cap,_⟩ := BKWSparseTail.profile G s bp V E hv he bad width num
  have := few_twos G s bp V E hv he bad width num
  unfold excluded at cut
  omega

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (cut : excluded G s) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact BKWSparseTail.local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num cut

end MathPapers.Combinatorics.BKWSparseTail
