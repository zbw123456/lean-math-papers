import MathPapers.Combinatorics.BKWMixedRestResult

/-! Arrange two surviving colours on a spoke before colouring either end vertex. -/
namespace MathPapers.Combinatorics.BKWMixedCubePair
open Finset

theorem outside (E A : Finset ℕ) (e : 4 ≤ E.card) (a : 4 ≤ A.card) (p : ℕ) :
    ∃ r ∈ A, 3 ≤ ((E.erase p).erase r).card := by
  by_cases large : 5 ≤ E.card
  · obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < A.card)
    have := pred_card_le_card_erase (s := E) (a := p)
    have := pred_card_le_card_erase (s := E.erase p) (a := r)
    exact ⟨r,hr,by omega⟩
  by_cases hit : p ∈ E
  · have size : (E.erase p).card = 3 := by rw [card_erase_of_mem hit]; omega
    obtain ⟨r,hr,miss⟩ := exists_mem_not_mem_of_card_lt_card
      (show (E.erase p).card < A.card by omega)
    exact ⟨r,hr,by rw [erase_eq_of_not_mem miss,size]⟩
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < A.card)
  rw [erase_eq_of_not_mem hit]
  exact ⟨r,hr,(Nat.sub_le_sub_right e 1).trans (pred_card_le_card_erase ..)⟩

theorem leave (E A B : Finset ℕ) (e : 4 ≤ E.card) (a : 4 ≤ A.card) (b : 4 ≤ B.card)
    (p : ℕ) : ∃ r ∈ A, ∃ s ∈ B, r ≠ s ∧ ∃ U : Finset ℕ, U.card = 2 ∧
      U ⊆ (E.erase r).erase s ∧ p ∉ U := by
  obtain ⟨r,hr,le⟩ := outside E A e a p
  have pos : 0 < (B.erase r).card := by
    have := pred_card_le_card_erase (s := B) (a := r)
    omega
  obtain ⟨s,hs⟩ := card_pos.mp pos
  have room : 2 ≤ (((E.erase p).erase r).erase s).card :=
    (Nat.sub_le_sub_right le 1).trans (pred_card_le_card_erase ..)
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp room
  refine ⟨r,hr,s,mem_of_mem_erase hs,(mem_erase.mp hs).1.symm,U,sz,?_,?_⟩
  · intro v hv
    have j := sub hv
    simp only [mem_erase] at j ⊢
    exact ⟨j.1,j.2.1,j.2.2.2⟩
  · intro q
    exact not_mem_erase _ _ (mem_of_mem_erase (mem_of_mem_erase (sub q)))

theorem reserve (X D E A B : Finset ℕ) (x : 5 ≤ X.card) (d : 3 ≤ D.card)
    (e : 4 ≤ E.card) (a : 4 ≤ A.card) (b : 4 ≤ B.card) :
    ∃ r ∈ A, ∃ s ∈ B, r ≠ s ∧ ∃ U : Finset ℕ, U.card = 2 ∧
      U ⊆ (E.erase r).erase s ∧ 4 ≤ ((X \ U) ∪ D).card := by
  by_cases big : 4 ≤ D.card
  · obtain ⟨r,hr,s,hs,k,U,sz,sub,_⟩ := leave E A B e a b 0
    exact ⟨r,hr,s,hs,k,U,sz,sub,big.trans (card_le_card subset_union_right)⟩
  obtain ⟨p,hp,out⟩ := exists_mem_not_mem_of_card_lt_card (show D.card < X.card by omega)
  obtain ⟨r,hr,s,hs,k,U,sz,sub,miss⟩ := leave E A B e a b p
  have inc : insert p D ⊆ (X \ U) ∪ D :=
    insert_subset (mem_union_left _ (mem_sdiff.mpr ⟨hp,miss⟩)) subset_union_right
  have := card_le_card inc
  rw [card_insert_of_not_mem out] at this
  exact ⟨r,hr,s,hs,k,U,sz,sub,by omega⟩

theorem actual (X Y U V : Finset ℕ) (x : 5 ≤ X.card) (y : 5 ≤ Y.card)
    (u : U.card = 2) (v : V.card = 2) (wide : 4 ≤ ((X \ U) ∪ (Y \ V)).card) (z w : ℕ) :
    ∃ p ∈ U, ∃ q ∈ V, p ≠ z ∧ q ≠ w ∧
      4 ≤ ((X.erase z).erase p ∪ (Y.erase w).erase q).card := by
  have ex (K : Finset ℕ) (k : K.card = 2) (r) : ∃ t ∈ K, t ≠ r := by
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < (K.erase r).card by rw [card_erase_eq_ite,k]; split <;> decide)
    exact ⟨t,mem_of_mem_erase h,(mem_erase.mp h).1⟩
  have sx : 4 ≤ (X.erase z).card := (Nat.sub_le_sub_right x 1).trans (pred_card_le_card_erase ..)
  have sy : 4 ≤ (Y.erase w).card := (Nat.sub_le_sub_right y 1).trans (pred_card_le_card_erase ..)
  by_cases hz : z ∈ U
  · obtain ⟨p,hp,pz⟩ := ex U u z
    by_cases hw : w ∈ V
    · obtain ⟨q,hq,qw⟩ := ex V v w
      refine ⟨p,hp,q,hq,pz,qw,wide.trans (card_le_card (union_subset_union ?_ ?_))⟩
      · intro t h
        obtain ⟨ht,out⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,ht⟩⟩
      · intro t h
        obtain ⟨ht,out⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,ht⟩⟩
    have le : 3 ≤ ((X.erase z).erase p).card :=
      (Nat.sub_le_sub_right sx 1).trans (pred_card_le_card_erase ..)
    obtain ⟨q,hq,h⟩ := BKWCrownBundleHall.choose_extra _ _ V 4 sy (show 4 ≤ ((X.erase z).erase p).card+1 by omega) v.ge
    exact ⟨p,hp,q,hq,pz,by rintro rfl; contradiction,by rwa [union_comm]⟩
  obtain ⟨q,hq,qw⟩ := ex V v w
  have le : 3 ≤ ((Y.erase w).erase q).card :=
    (Nat.sub_le_sub_right sy 1).trans (pred_card_le_card_erase ..)
  obtain ⟨p,hp,h⟩ := BKWCrownBundleHall.choose_extra _ _ U 4 sx
    (show 4 ≤ ((Y.erase w).erase q).card+1 by omega) u.ge
  exact ⟨p,hp,q,hq,by rintro rfl; contradiction,qw,h⟩

end MathPapers.Combinatorics.BKWMixedCubePair
