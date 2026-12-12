import MathPapers.Combinatorics.BKWFourDisjointRigid

namespace MathPapers.Combinatorics.BKWFourDisjointTwo
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
theorem sparse (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (dis : apart G s V) (bad : ¬∃ t, totalLegal G V E t)
    (Y : Nodes n) (subY : Y⊆tight G s V) (x) (hx : x∈shoreSet s false)
    (out : x∉Y.biUnion (exits G V E)) : (nbr G Y x).card≤1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨ym,ya⟩ := mem_filter.mp hy
  obtain ⟨zm,za⟩ := mem_filter.mp hz
  have a := BKWFourDisjointRigid.close G s bp width num V E hv he dis bad x hx y (subY ym) ya
    (fun h => out (mem_biUnion.mpr ⟨y,ym,h⟩))
  have b := BKWFourDisjointRigid.close G s bp width num V E hv he dis bad x hx z (subY zm) za
    (fun h => out (mem_biUnion.mpr ⟨z,zm,h⟩))
  by_contra ne
  have sep := dis y (mem_filter.mp (subY ym)).1 z (mem_filter.mp (subY zm)).1 ne
  have bound := card_le_card (union_subset
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get y).toFinset))
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get z).toFinset)))
  rw [card_union_of_disjoint (sep.mono (inter_subset_right) (inter_subset_right))] at bound
  have := BKWFourBankVolume.load G s bp width y (mem_filter.mp (subY ym)).1
  have := degree_le_max G y
  omega

theorem reduction (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (dis : apart G s V) (bad : ¬∃ t, totalLegal G V E t) :
    ∃ (Y : Nodes n) (z : Fin n), Y⊆tight G s V ∧ z∈hard G s ∧ z∉Y ∧ hard G s=insert z Y ∧
      ∀ x∈shoreSet s false, x∉Y.biUnion (exits G V E) ∧ (nbr G Y x).card=1 := by
  obtain ⟨Y,subY,short⟩ := deficiency G s bp width V E hv he bad
  have inc : Y⊆hard G s := subY.trans (filter_subset _ _)
  have size := card_le_card inc
  rw [allowance,if_pos num.le] at short
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  have many (x) (hx : x∈shoreSet s false) :=
    (always G s bp width num V E hv dis bad w ok x hx).2
  have less : Y.card<3 := by
    by_contra! h
    obtain ⟨x,hx,out⟩ := exists_mem_not_mem_of_card_lt_card
      (by omega : (Y.biUnion (exits G V E)).card<(shoreSet s false).card)
    have one := sparse G s bp width num V E hv he dis bad Y subY x hx out
    rw [eq_of_subset_of_card_le inc (num.le.trans h)] at one
    have := many x hx
    omega
  have rest : (hard G s \ Y).card=1 := by rw [card_sdiff inc]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp rest
  have zm := mem_sdiff.mp (show z∈hard G s \ Y by simp [hz])
  have eq : hard G s=insert z Y := by rw [insert_eq,←hz,sdiff_union_of_subset inc]
  refine ⟨Y,z,subY,zm.1,zm.2,eq,fun x hx => ?_⟩
  have out : x∉Y.biUnion (exits G V E) := by
    rw [card_eq_zero.mp (show (Y.biUnion (exits G V E)).card=0 by omega)]
    simp
  have one := sparse G s bp width num V E hv he dis bad Y subY x hx out
  have sub : nbr G (hard G s) x⊆insert z (nbr G Y x) := by
    intro v hv'
    obtain ⟨mem,adj⟩ := mem_filter.mp hv'
    rw [eq] at mem
    exact mem_insert.mpr ((mem_insert.mp mem).imp_right fun h => mem_filter.mpr ⟨h,adj⟩)
  have := (many x hx).trans ((card_le_card sub).trans (card_insert_le ..))
  exact ⟨out,by omega⟩

end MathPapers.Combinatorics.BKWFourDisjointTwo
