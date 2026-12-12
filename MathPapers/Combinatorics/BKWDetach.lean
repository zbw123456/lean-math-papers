import MathPapers.Combinatorics.BKWDetachProfile

namespace MathPapers.Combinatorics.BKWDetach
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

def balanced (G : Multi n m) (T : Nodes n) :=
  ∀ y∈T, ∀ e, incident G y e → ∀ x, incident G x e → x≠y →
    (star G y).card≤degree G (strip G T) x

theorem sufficient (G : Multi n m) (T : Nodes n) (E : Input m ℕ)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bal : balanced G T) : demand G T E := by
  intro y hy e iy x ix xy
  have le : (star G x).card≤endpointMax G e := by
    unfold endpointMax
    rcases ix with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  rw [Nat.sub_eq_zero_of_le (bal y hy e iy x ix xy),Nat.add_zero]
  exact (Nat.add_le_add_right le 1).trans (he e)

theorem detach (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (T : Nodes n) (side : T⊆shoreSet s true) (easy : Disjoint T (hard G s))
    (nonempty : (strip G T).Nonempty) (room : demand G T E) : ∃ t, totalLegal G V E t := by
  by_contra bad
  have large := (BKWFourDisjointCases.obstruction G s bp V E hv he bad width num).2.1
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) large)
  have sat := (saturated G s V (standard G s V hv) z hz).1
  have hz' := (mem_filter.mp hz).1
  have eq := preserve G s bp T side z (mem_filter.mp (mem_filter.mp hz').1).2
    (fun h => disjoint_left.mp easy h hz') sat
  let A := edges (remainder G T)
  let F := select G A
  have bp' : twoColor F univ s := fun x a y b h => bp x a y b (sub_link G A x y h)
  have hv' (v) : maxDegree F+2≤(V.get v).toFinset.card := by
    change maxDegree (select G (edges (remainder G T)))+2≤_
    rw [eq]
    exact hv v
  have he' := BKWDetachSelect.budget G A E he
  have few : (hard F s).card≤3 := (card_le_card (shrink_hard G s A eq)).trans num.le
  have small (y) (hy : y∈T) : (star G y).card+(nbr G univ y).card<(V.get y).toFinset.card := by
    by_contra! h
    exact disjoint_left.mp easy hy (mem_filter.mpr ⟨side hy,(hv y).trans h⟩)
  apply bad
  refine extend_table G s bp V E T small room (fun i => (Nat.succ_pos _).trans_le (he i)) ?_
  by_cases le : (hard F s).card≤2
  · exact BKWFourBank.local_lists F s bp' width.le V _ hv' he' (.inr (.inl (.inl le)))
  obtain ⟨e,heT⟩ := nonempty
  have ne := bp (G.first.get e) (mem_univ _) (G.second.get e) (mem_univ _) ⟨e,.inl ⟨rfl,rfl⟩⟩
  have pick : ∃ x∈shoreSet s false, incident G x e := by
    cases h : s (G.first.get e) with
    | false => exact ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,.inl rfl⟩
    | true =>
      have q : s (G.second.get e)=false := by cases a : s (G.second.get e); rfl; exact (ne (h.trans a.symm)).elim
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,q⟩,.inr rfl⟩
  obtain ⟨x,hx,hit⟩ := pick
  exact BKWThreeFull.local_lists F s bp' V _ hv' he' width (by omega) x (lost G s T eq x hx e hit heT)

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (T : Nodes n) (side : T⊆shoreSet s true) (easy : Disjoint T (hard G s))
    (nonempty : (strip G T).Nonempty) (bal : balanced G T) : ∃ t, totalLegal G V E t :=
  detach G s bp V E hv he width num T side easy nonempty (sufficient G T E he bal)

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (T : Nodes n) (side : T⊆shoreSet s true) (easy : Disjoint T (hard G s))
    (nonempty : (strip G T).Nonempty) (bal : balanced G T) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num T side easy nonempty bal

end MathPapers.Combinatorics.BKWDetach
