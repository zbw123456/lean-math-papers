import MathPapers.Combinatorics.BKWFourDisjointFourth

namespace MathPapers.Combinatorics.BKWFourDisjointWide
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
open BKWFourBankPair BKWTenFourPairs

theorem wide (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)

    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (t) (ht : t∈hard G s) (large : (star G t).card+4≤(V.get t).toFinset.card) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  have room := standard G s V hv
  obtain ⟨y,z,yz,eq⟩ := card_eq_two.mp (show ((hard G s).erase t).card=2 by
    rw [card_erase_of_mem ht,num])
  have shape : hard G s={t,y,z} := by rw [←eq,insert_erase ht]
  have ty : t≠y := Ne.symm (mem_erase.mp (show y∈(hard G s).erase t by simp [eq])).1
  have tz : t≠z := Ne.symm (mem_erase.mp (show z∈(hard G s).erase t by simp [eq])).1
  have sep : Disjoint (V.get y).toFinset (V.get z).toFinset := by
    apply disjoint_left.mpr
    intro c cy cz
    have share (v) (h : v∈hard G s) (ne : v≠t) : c∈(V.get v).toFinset := by
      have inside := mem_erase.mpr ⟨ne,h⟩
      rw [eq] at inside
      rcases mem_insert.mp inside with rfl|e
      · exact cy
      · exact (mem_singleton.mp e).symm ▸ cz
    have b := BKWFourDisjointShared.bound G s bp V E hv he bad t ht c share
    have u := upper G s bp V E hv he bad width t c
    omega
  have block (w) (hw : coloring G E w) (a b)
      (ha : a∈paletteAt G V w y) (hb : b∈paletteAt G V w z) :
      ∃ x∈shoreSet s false, paletteAt G V w x⊆picked G x y z a b := by
    have four : 4≤(paletteAt G V w t).card := by
      have := residual_count G V w t
      unfold paletteAt
      omega
    exact necessary G s bp V E hv bad width y z t shape ty tz yz w hw four
      (sep.mono (sub_list ..) (sub_list ..)) a b ha hb
  have obs (w) (hw : coloring G E w) :
      Disjoint (paletteAt G V w y) (paletteAt G V w z) ∧ (paletteAt G V w y).card=2 ∧
      (paletteAt G V w z).card=2 ∧ ∀ x : ↥(shoreSet s false), (paletteAt G V w x.val).card=2 := by
    apply rigid (fun x : ↥(shoreSet s false) => paletteAt G V w x.val) _ _ (by simpa using width)
      (fun x => two G s V room w _) (two G s V room w _) (two G s V room w _)
    rintro ⟨A,left,⟨a,ha,aa⟩,⟨b,hb,ba⟩⟩
    obtain ⟨x,hx,sub⟩ := block w hw a b ha hb
    obtain ⟨d,hd,dn⟩ := left ⟨x,hx⟩
    obtain ⟨_,_,e⟩ := mem_image.mp (sub hd)
    apply dn
    rw [←e]
    split <;> assumption
  obtain ⟨v,hv',_⟩ := avoid G s bp E he 0
  obtain ⟨a,ha⟩ := card_pos.mp ((by decide : 0<2).trans_le (two G s V room v y))
  obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0<2).trans_le (two G s V room v z))
  obtain ⟨x,hx,sub⟩ := block v hv' a b ha hb
  have both : nbr G {y,z} x={y,z} := eq_of_subset_of_card_le (filter_subset _ _)
    (Finset.card_le_two.trans ((two G s V room v x).trans ((card_le_card sub).trans card_image_le)))
  have hy : linked G y x := BKWVertexGraph.swap G (mem_filter.mp
    (show y∈nbr G {y,z} x by simp [both])).2
  have hz : linked G z x := BKWVertexGraph.swap G (mem_filter.mp
    (show z∈nbr G {y,z} x by simp [both])).2
  have tx := forced G s bp V E room he x (fun w hw => (obs w hw).2.2.2 ⟨x,hx⟩)
  have large (v : Fin n) (h : v∈hard G s) (rel : linked G v x)
      (small : ∀ w, coloring G E w → ((residual G V w).get v).toFinset.card=2) :
      maxDegree G+1≤((V.get x).toFinset ∩ (V.get v).toFinset).card := by
    obtain ⟨w,hw,_⟩ := avoid G s bp E he 0
    obtain ⟨i,hix,hiv⟩ : ∃ i, incident G x i ∧ incident G v i := by
      obtain ⟨i,h'|h'⟩ := rel
      · exact ⟨i,Or.inr h'.2.symm,Or.inl h'.1.symm⟩
      · exact ⟨i,Or.inl h'.1.symm,Or.inr h'.2.symm⟩
    have le : (star G v).card≤endpointMax G i := by
      unfold endpointMax
      rcases hiv with a|a
      · rw [a]; exact le_max_left ..
      · rw [a]; exact le_max_right ..
    have := (room.2 v (mem_filter.mp h).1).trans (residual_count G V w v)
    have := small w hw
    have tv := forced G s bp V E room he v small
    exact (by omega : maxDegree G+1≤endpointMax G i+1).trans
      ((he i).trans (card_le_card (subset_inter (tx.2 i hix) (tv.2 i hiv))))
  have a := large y (by simp [shape]) hy (fun w hw => (obs w hw).2.1)
  have b := large z (by simp [shape]) hz (fun w hw => (obs w hw).2.2.1)
  have bound := card_le_card (union_subset
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get y).toFinset))
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get z).toFinset)))
  rw [card_union_of_disjoint (sep.mono (inter_subset_right) (inter_subset_right))] at bound
  have := tx.1
  have := BKWFourBankVolume.load G s bp width y (by simp [shape])
  have := degree_le_max G y
  omega

end MathPapers.Combinatorics.BKWFourDisjointWide
