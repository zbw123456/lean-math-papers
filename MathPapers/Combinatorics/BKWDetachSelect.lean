import MathPapers.Combinatorics.BKWDetachEdges

namespace MathPapers.Combinatorics.BKWDetachSelect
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

theorem star_map (G : Multi n m) (A : Nodes m) (x) :
    (star (select G A) x).map (embed A)=star G x ∩ A := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,member A i⟩
    simpa only [incident,left,right] using (mem_filter.mp hi).2
  intro h
  obtain ⟨hit,mem⟩ := mem_inter.mp h
  refine mem_map.mpr ⟨index A e mem,?_,embed_index A e mem⟩
  simpa [BKWCut.star,incident] using hit

theorem shrink (G : Multi n m) (A : Nodes m) (x) :
    (star (select G A) x).card≤(star G x).card := by
  rw [←card_map (f:=embed A),star_map]
  exact card_le_card inter_subset_left

theorem sub_link (G : Multi n m) (A : Nodes m) (x y) (h : linked (select G A) x y) :
    linked G x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨embed A i,by simpa only [left,right] using hi⟩

theorem fewer (G : Multi n m) (A : Nodes m) (x) :
    (nbr (select G A) univ x).card≤(nbr G univ x).card :=
  card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,sub_link G A x y (mem_filter.mp hy).2⟩

theorem budget (G : Multi n m) (A : Nodes m) (E : Input m ℕ)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) (e) :
    endpointMax (select G A) e+1≤((takeInput A E).get e).toFinset.card := by
  rw [take_get]
  apply le_trans _ (he (embed A e))
  unfold endpointMax
  rw [left,right]
  exact Nat.add_le_add_right (max_le_max (shrink G A _) (shrink G A _)) 1

theorem deleted (G : Multi n m) (T : Nodes n) (e) :
    e∈edges (remainder G T) ↔ G.first.get e∉T ∧ G.second.get e∉T := by
  simp [edges,remainder,line,mem_tags,strip,BKWSevenAlternator.rows,not_or]

end MathPapers.Combinatorics.BKWDetachSelect
