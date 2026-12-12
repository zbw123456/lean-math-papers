import MathPapers.Combinatorics.BKWFourMixedLast

namespace MathPapers.Combinatorics.BKWFourMixedHall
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
open BKWFourTwo
open BKWFourMixedLast
theorem none_left (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (t) (ht : t∈hard G s) (big : (star G t).card+3≤(V.get t).toFinset.card) :
    (hard G s).erase t⊆tight G s V ∧
    ∀ y∈(hard G s).erase t, exits G V E y=∅ := by
  obtain ⟨Y,sub,miss⟩ := deficiency G s bp width V E (standard G s V hv) he bad
  rw [allowance,if_pos num.le] at miss
  have inside : Y⊆(hard G s).erase t := by
    intro y hy
    obtain ⟨mem,le⟩ := mem_filter.mp (sub hy)
    exact mem_erase.mpr ⟨fun eq => by subst y; omega,mem⟩
  have size : ((hard G s).erase t).card=2 := by rw [card_erase_of_mem ht,num]
  have eq := eq_of_subset_of_card_le inside (by omega)
  rw [←eq]
  have := card_le_card inside
  refine ⟨sub,fun y hy => subset_empty.mp ?_⟩
  intro x hx
  have zero := card_eq_zero.mp (show (Y.biUnion (exits G V E)).card=0 by omega)
  have mem : x∈Y.biUnion (exits G V E) := mem_biUnion.mpr ⟨y,hy,hx⟩
  rwa [zero] at mem

theorem overlap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s) (t) (ht : t∈hard G s)
    (big : (star G t).card+3≤(V.get t).toFinset.card) :
    ∃ c, ∀ y∈hard G s, y≠t → c∈(V.get y).toFinset := by
  obtain ⟨size,adj,fixed⟩ := anchors G s bp V E hv he bad width num x hx t ht big
  obtain ⟨inc,none⟩ := none_left G s bp V E hv he bad width num t ht big
  let P := (V.get x).toFinset
  let loss (y) := P \ (V.get y).toFinset
  have tiny (y) (hy : y∈(hard G s).erase t) : (loss y).card≤1 := by
    have link : linked G x y := (mem_filter.mp
      (show y∈nbr G (hard G s) x from adj.symm ▸ (mem_erase.mp hy).2)).2
    have ne : x≠y := fun e => bp _ (mem_univ _) _ (mem_univ _) link (congrArg s e)
    obtain ⟨i,hix,hiy⟩ : ∃ i, incident G x i ∧ incident G y i := by
      obtain ⟨i,h|h⟩ := link
      · exact ⟨i,.inl h.1.symm,.inr h.2.symm⟩
      · exact ⟨i,.inr h.2.symm,.inl h.1.symm⟩
    have le : (star G y).card≤endpointMax G i := by
      unfold endpointMax
      rcases hiy with h|h
      · rw [h]; exact le_max_left ..
      · rw [h]; exact le_max_right ..
    rw [(saturated G s V (standard G s V hv) y (inc hy)).1] at le
    have sub : (E.get i).toFinset⊆(V.get y).toFinset := by
      intro c hc
      by_contra out
      have mem : x∈exits G V E y := mem_filter.mpr ⟨mem_univ _,ne,i,hix,hiy,c,mem_sdiff.mpr ⟨hc,out⟩⟩
      rw [none y hy] at mem
      contradiction
    have both : (E.get i).toFinset⊆P ∩ (V.get y).toFinset := subset_inter (fixed i hix) sub
    have := (he i).trans (card_le_card both)
    have := card_sdiff_add_card_inter P (V.get y).toFinset
    have card : P.card=maxDegree G+2 := size
    unfold loss
    omega
  have cap : (((hard G s).erase t).biUnion loss).card≤2 := calc
    _ ≤ ∑ y ∈ (hard G s).erase t, (loss y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ (hard G s).erase t, 1 := sum_le_sum tiny
    _ = _ := by simp [card_erase_of_mem ht,num]
  have high := degree_le_max G x
  have low := neighbor_degree G univ x
  have sub : nbr G (hard G s) x⊆nbr G univ x := filter_subset_filter _ (subset_univ _)
  have b := (card_le_card sub).trans (low.trans high)
  rw [adj,num] at b
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (by unfold P; omega : (((hard G s).erase t).biUnion loss).card<P.card)
  refine ⟨c,fun y hy ne => ?_⟩
  by_contra miss
  exact out (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne,hy⟩,mem_sdiff.mpr ⟨hc,miss⟩⟩)

end MathPapers.Combinatorics.BKWFourMixedHall
