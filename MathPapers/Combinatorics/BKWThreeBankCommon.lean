import MathPapers.Combinatorics.BKWThreeBankForce

namespace MathPapers.Combinatorics.BKWThreeBankCommon
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWThreeBankForce BKWShorePrecolor

theorem common (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (c : ℕ) (inside : ∀ x∈shoreSet s false, c∈V.get x) :
    ∃ z, totalLegal G V E z := by
  have room (i) : endpointMax G i≤((E.get i).toFinset.erase c).card := by
    have := pred_card_le_card_erase (s:=(E.get i).toFinset) (a:=c)
    have := he i
    omega
  have last (y) (_ : s y=true) :
      (star G y).card < ((V.get y).toFinset \ neighborColors G (fun _ => c) y).card := by
    have sub : neighborColors G (fun _ => c) y ⊆ {c} := by
      intro z hz
      obtain ⟨_,_,eq⟩ := mem_image.mp hz
      exact mem_singleton.mpr eq.symm
    have bound := card_le_card sub
    rw [card_singleton] at bound
    have := card_le_card_sdiff_add_card (s:=(V.get y).toFinset) (t:=neighborColors G (fun _ => c) y)
    have := hv y
    have := degree_le_max G y
    omega
  obtain ⟨z,_,ok,_⟩ := BKWShorePrecolor.solve_correct G s bp V E (fun _ => c)
    (fun x hx => inside x (mem_filter.mpr ⟨mem_univ _,hx⟩)) room last
  exact ⟨z,ok⟩

theorem triple (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=3) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (full : 3≤(nbr G univ y).card) : ∃ z, totalLegal G V E z := by
  classical
  by_contra bad
  let X := shoreSet s false
  let P := (V.get y).toFinset
  let gaps (x) := P \ (V.get x).toFinset
  obtain ⟨w,_,hw⟩ := local_edges G E ⟨s,bp⟩ (fun e => le_trans (Nat.le_succ _) (he e))
  obtain ⟨dy,sy,_⟩ := tight G s bp V E hv width num bad y (.inr hy) w hw
  have sy' : P.card=maxDegree G+2 := sy
  have eq : nbr G univ y=X := eq_of_subset_of_card_le
    (BKWThreeBankVolume.sub G s bp y (mem_filter.mp (mem_filter.mp hy).1).2) (width.le.trans full)
  have short (x) (hx : x∈X) : (gaps x).card≤1 := by
    have adj : linked G y x := (mem_filter.mp (show x∈nbr G univ y from eq.symm ▸ hx)).2
    obtain ⟨e,ends⟩ := adj
    have inc : incident G y e ∧ incident G x e := by
      rcases ends with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨.inl a.symm,.inr b.symm⟩
      · exact ⟨.inr b.symm,.inl a.symm⟩
    have le : (star G y).card≤endpointMax G e := by
      unfold endpointMax
      rcases inc.1 with h|h
      · rw [h]; exact le_max_left ..
      · rw [h]; exact le_max_right ..
    have both : (E.get e).toFinset⊆P ∩ (V.get x).toFinset := subset_inter
      (rigid G s bp V E hv he width num bad y (.inr hy) e inc.1)
      (rigid G s bp V E hv he width num bad x (.inl hx) e inc.2)
    have := (he e).trans (card_le_card both)
    have := card_sdiff_add_card_inter P (V.get x).toFinset
    unfold gaps
    omega
  have cap : (X.biUnion gaps).card≤3 := calc
    _ ≤ ∑ x ∈ X, (gaps x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X, 1 := sum_le_sum short
    _ = 3 := by simp [X,width]
  obtain ⟨c,hc⟩ : (P \ X.biUnion gaps).Nonempty := by
    apply card_pos.mp
    have := card_le_card_sdiff_add_card (s:=P) (t:=X.biUnion gaps)
    have := neighbor_degree G univ y
    omega
  apply bad
  apply common G s bp V E hv he c
  intro x hx
  by_contra out
  exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨(mem_sdiff.mp hc).1,
    fun h => out (List.mem_toFinset.mp h)⟩⟩)

end MathPapers.Combinatorics.BKWThreeBankCommon
