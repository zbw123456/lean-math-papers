import MathPapers.Combinatorics.BKWSparseTailCharges

namespace MathPapers.Combinatorics.BKWSparseTailVolume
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

theorem volume (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) :
    (∑ y ∈ tailSet G s, (star G y).card)+(∑ y ∈ hard G s, (star G y).card)≤4*maxDegree G := by
  have dj : Disjoint (tailSet G s) (hard G s) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (mem_filter.mp hy).1).2
  have sub : tailSet G s ∪ hard G s⊆shoreSet s true :=
    union_subset ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
  rw [←sum_union dj]
  calc
    _ ≤ ∑ y ∈ shoreSet s true, (star G y).card := sum_le_sum_of_subset sub
    _ = ∑ x ∈ shoreSet s false, (star G x).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ ≤ ∑ _ ∈ shoreSet s false, maxDegree G := sum_le_sum (fun x _ => degree_le_max G x)
    _ = _ := by simp [width]

theorem hard_mass (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    3*maxDegree G≤(∑ y ∈ hard G s, (star G y).card)+1 := by
  obtain ⟨_,many,near,_⟩ := BKWFourDisjointCases.obstruction G s bp V E hv he bad width num
  let H := hard G s
  let U := tight G s V
  have sub : U⊆H := filter_subset _ _
  have gap : (H \ U).card≤1 := by rw [card_sdiff sub]; unfold H U; omega
  have cheap (y) (hy : y∈H \ U) : maxDegree G≤(star G y).card+1 := by
    have := near y (mem_sdiff.mp hy).1
    have := hv y
    omega
  have lo : (∑ _ ∈ H \ U, maxDegree G) ≤ ∑ y ∈ H \ U, ((star G y).card+1) := sum_le_sum cheap
  rw [sum_add_distrib] at lo
  have full : (∑ _ ∈ U, maxDegree G) = ∑ y ∈ U, (star G y).card :=
    sum_congr rfl fun y hy => (saturated G s V (standard G s V hv) y hy).1.symm
  have cap := Nat.add_le_add lo full.le
  rw [sum_sdiff sub,add_right_comm, sum_sdiff sub] at cap
  have eh : H.card=3 := num
  simp [eh] at cap
  change 3*maxDegree G≤(∑ y ∈ H, (star G y).card)+1
  omega

theorem upper (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    (∑ y ∈ tailSet G s, (star G y).card)≤maxDegree G+1 := by
  have := volume G s bp width
  have := hard_mass G s bp V E hv he bad width num
  omega

end MathPapers.Combinatorics.BKWSparseTailVolume
