import MathPapers.Combinatorics.BKWSparseTailVolume

namespace MathPapers.Combinatorics.BKWSparseTailLower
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

theorem row_full (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈shoreSet s false) :
    (star G x).card=maxDegree G := by
  by_contra miss
  exact bad (BKWThreeFull.local_lists G s bp V E hv he width num x
    (mem_sdiff.mpr ⟨hx,fun h => miss (mem_filter.mp h).2⟩))

theorem total (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    (∑ y ∈ tailSet G s, (star G y).card)+(∑ y ∈ hard G s, (star G y).card)=4*maxDegree G := by
  have dj : Disjoint (tailSet G s) (hard G s) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (mem_filter.mp hy).1).2
  have sub : tailSet G s ∪ hard G s⊆shoreSet s true :=
    union_subset ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
  rw [←sum_union dj]
  calc
    _ = ∑ y ∈ shoreSet s true, (star G y).card := by
      refine sum_subset sub ?_
      intro y hy out
      by_contra ne
      have off : y∉hard G s := fun h => out (mem_union_right _ h)
      exact out (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,off⟩,Nat.pos_of_ne_zero ne⟩))
    _ = ∑ x ∈ shoreSet s false, (star G x).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ = ∑ _ ∈ shoreSet s false, maxDegree G :=
      sum_congr rfl fun x hx => row_full G s bp V E hv he bad width num x hx
    _ = _ := by simp [width]

theorem lower (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    maxDegree G≤(∑ y ∈ tailSet G s, (star G y).card) := by
  have full := total G s bp V E hv he bad width num
  have cap : (∑ y ∈ hard G s, (star G y).card)≤3*maxDegree G := calc
    _ ≤ ∑ _ ∈ hard G s, maxDegree G := sum_le_sum (fun y _ => degree_le_max G y)
    _ = _ := by simp [num]
  omega

theorem range (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (y) (hy : y∈tailSet G s) :
    2≤(star G y).card ∧ (star G y).card<maxDegree G := by
  obtain ⟨z,hz,x,_,link,low⟩ := stuck G s bp V E hv he bad width num {y}
    (singleton_subset_iff.mpr hy) (singleton_nonempty _)
  have zy := mem_singleton.mp hz
  subst z
  have one : 0<(nbr G {y} x).card := card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_singleton_self _,link⟩⟩
  have := distinct_bound G {y} x
  refine ⟨by omega,?_⟩
  have many := plural G (shoreSet s false) y (fun A h => stuck G s bp V E hv he bad width num A
    (h.trans (singleton_subset_iff.mpr hy)))
  obtain ⟨side,out⟩ := mem_sdiff.mp (mem_filter.mp hy).1
  by_contra! cap
  exact out (mem_filter.mpr ⟨side,by omega⟩)

end MathPapers.Combinatorics.BKWSparseTailLower
