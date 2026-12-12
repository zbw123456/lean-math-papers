import MathPapers.Combinatorics.BKWThreeBankResidual

namespace MathPapers.Combinatorics.BKWThreeBankForce
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWShorePrecolor

theorem force (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (E : Input m ℕ) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (e) (c) (hc : c∈E.get e) : ∃ w, coloring G E w ∧ w.get e=c := by
  let L := edgeLists G s (fun _ => c) E
  have room (i) : endpointMax G i≤(L.get i).toFinset.card := by
    rw [show L=edgeLists G s (fun _ => c) E from rfl,edge_palette]
    have := pred_card_le_card_erase (s:=(E.get i).toFinset) (a:=c)
    have := he i
    omega
  obtain ⟨w,_,mem,ok⟩ := local_edges G L ⟨s,bp⟩ room
  have valid (i) : w.get i∈E.get i ∧ w.get i≠c := (edge_mem ..).mp (mem i)
  let v := Vector.ofFn fun i => if i=e then c else w.get i
  refine ⟨v,⟨fun i => ?_,fun i j adj eq => ?_⟩,by simp [v,BKWRegularize.row_get]⟩
  · by_cases h : i=e
    · simpa [v,BKWRegularize.row_get,h] using hc
    · simpa [v,BKWRegularize.row_get,h] using (valid i).1
  · simp only [v,BKWRegularize.row_get] at eq
    split at eq <;> split at eq
    · exact ‹i=e›.trans ‹j=e›.symm
    · exact ((valid j).2 eq.symm).elim
    · exact ((valid i).2 eq).elim
    · exact ok i j adj eq

theorem tight (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (width : (shoreSet s false).card=3) (num : (hard G s).card=3)
    (bad : ¬∃ z, totalLegal G V E z) (t) (ht : t∈shoreSet s false ∨ t∈hard G s)
    (w) (hw : coloring G E w) :
    (star G t).card=maxDegree G ∧ (V.get t).toFinset.card=maxDegree G+2 ∧ used G w t⊆(V.get t).toFinset := by
  have low : ¬3≤((residual G V w).get t).toFinset.card := fun h =>
    bad (BKWThreeBankResidual.complete G s bp V E w hw hv width num t ht h)
  let P := (V.get t).toFinset
  let Q := used G w t
  have eq : ((residual G V w).get t).toFinset=P \ Q := by
    ext c
    simp [P,Q,residual_mem]
  rw [eq] at low
  have h : maxDegree G+2≤P.card := hv t
  have deg : Q.card≤(star G t).card := card_image_le
  have le := degree_le_max G t
  have sum := card_sdiff_add_card_inter P Q
  have bound : (P ∩ Q).card≤Q.card := card_le_card inter_subset_right
  have big : P ∩ Q=Q := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨by omega,show P.card=maxDegree G+2 from by omega,
    show Q⊆P from fun c hc => (mem_inter.mp (show c∈P ∩ Q from big.symm ▸ hc)).1⟩

theorem rigid (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=3) (num : (hard G s).card=3)
    (bad : ¬∃ z, totalLegal G V E z) (t) (ht : t∈shoreSet s false ∨ t∈hard G s) (e)
    (inc : incident G t e) : (E.get e).toFinset⊆(V.get t).toFinset := by
  intro c hc
  obtain ⟨w,ok,eq⟩ := force G s bp E he e c (List.mem_toFinset.mp hc)
  exact (tight G s bp V E hv width num bad t ht w ok).2.2
    (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,inc⟩,eq⟩)

end MathPapers.Combinatorics.BKWThreeBankForce
