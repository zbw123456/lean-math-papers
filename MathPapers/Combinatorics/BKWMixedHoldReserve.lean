import MathPapers.Combinatorics.BKWMixedHoldArm

namespace MathPapers.Combinatorics.BKWMixedHoldReserve
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}

open BKWMixedHoldArm BKWMixedChainRoom

theorem keep_two (E A : Finset ℕ) (e : 3 ≤ E.card) (a : 3 ≤ A.card) (p : ℕ) :
    ∃ r ∈ A, 2 ≤ ((E.erase p).erase r).card := by
  by_cases large : 4 ≤ E.card
  · obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < A.card)
    have := pred_card_le_card_erase (s := E) (a := p)
    have := pred_card_le_card_erase (s := E.erase p) (a := r)
    exact ⟨r,hr,by omega⟩
  by_cases hit : p ∈ E
  · have size : (E.erase p).card = 2 := by rw [card_erase_of_mem hit]; omega
    obtain ⟨r,hr,miss⟩ := exists_mem_not_mem_of_card_lt_card
      (show (E.erase p).card < A.card by omega)
    exact ⟨r,hr,by rw [erase_eq_of_not_mem miss,size]⟩
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < A.card)
  rw [erase_eq_of_not_mem hit]
  exact ⟨r,hr,(Nat.sub_le_sub_right e 1).trans (pred_card_le_card_erase ..)⟩

theorem fixed_color (X D E A : Finset ℕ) (x : 5 ≤ X.card) (d : 3 ≤ D.card)
    (e : 4 ≤ E.card) (a : 4 ≤ A.card) (q : ℕ) :
    ∃ r ∈ A, r ≠ q ∧ ∃ U : Finset ℕ, U.card = 2 ∧ U ⊆ E ∧ q ∉ U ∧ r ∉ U ∧
      4 ≤ ((X \ U) ∪ D).card := by
  have p : ∃ t, ∀ U : Finset ℕ, t ∉ U → 4 ≤ ((X \ U) ∪ D).card := by
    by_cases big : 4 ≤ D.card
    · exact ⟨0,fun _ _ => big.trans (card_le_card subset_union_right)⟩
    obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card (show D.card < X.card by omega)
    refine ⟨t,?_⟩
    intro U no
    have inc : insert t D ⊆ (X \ U) ∪ D :=
      insert_subset (mem_union_left _ (mem_sdiff.mpr ⟨ht,no⟩)) subset_union_right
    have := card_le_card inc
    rw [card_insert_of_not_mem out] at this
    omega
  obtain ⟨t,good⟩ := p
  obtain ⟨r,hr,more⟩ := keep_two (E.erase q) (A.erase q)
    ((Nat.sub_le_sub_right e 1).trans (pred_card_le_card_erase ..))
    ((Nat.sub_le_sub_right a 1).trans (pred_card_le_card_erase ..)) t
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp more
  have inside {i} (hi : i ∈ U) := mem_of_mem_erase (mem_of_mem_erase (sub hi))
  exact ⟨r,mem_of_mem_erase hr,(mem_erase.mp hr).1,U,sz,fun _ k => mem_of_mem_erase (inside k),
    fun k => not_mem_erase _ _ (inside k),fun k => not_mem_erase _ _ (sub k),
    good U (fun k => not_mem_erase _ _ (mem_of_mem_erase (sub k)))⟩

theorem left_pick (L : Fin m → Finset ℕ) (A B : Nodes m) (two : A.card = 2)
    (one : (A ∩ B).card ≤ 1) (X D E : Finset ℕ) (x : 5 ≤ X.card) (d : 3 ≤ D.card)
    (e : 4 ≤ E.card) (s : ∀ k, 4 ≤ (L k).card) (R : Fin m → ℕ) (old : ∀ k ∈ B, R k ∈ L k) :
    ∃ U : Finset ℕ, U.card = 2 ∧ U ⊆ E ∧ 4 ≤ ((X \ U) ∪ D).card ∧
      ∃ c, BKWMixedCubeReserve.Pick L A U c ∧ ∀ k ∈ A ∩ B, c k = R k := by
  rcases (A ∩ B).eq_empty_or_nonempty with empty|⟨k,hk⟩
  · obtain ⟨U,p,q,r,c,good⟩ := two_rows L A two X D E x d e s
    exact ⟨U,p,q,r,c,good,by simp [empty]⟩
  have has := (mem_inter.mp hk).1
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase k).card by rw [card_erase_of_mem has,two]; decide)
  have ne := (mem_erase.mp hj).1
  have eq : A = {k,j} := (eq_of_subset_of_card_le
    (insert_subset has (singleton_subset_iff.mpr (mem_of_mem_erase hj))) (by simp [two,ne.symm])).symm
  obtain ⟨r,hr,neq,U,sz,sub,no,miss,wide⟩ := fixed_color X D E (L j) x d e (s j) (R k)
  let c (a) := if a=k then R k else r
  refine ⟨U,sz,sub,wide,c,⟨?_,?_⟩,?_⟩
  · intro l hl m hm h
    simp only [mem_coe,eq,mem_insert,mem_singleton] at hl hm
    rcases hl with rfl|rfl <;> rcases hm with rfl|rfl <;> simp [c,ne,neq,neq.symm] at h ⊢
  · intro l hl
    simp only [eq,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · simpa [c] using And.intro (old _ (mem_inter.mp hk).2) no
    · simpa [c,ne] using And.intro hr miss
  · intro l hl
    rw [card_le_one.mp one _ hl _ hk]
    simp [c]

theorem protect (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (s : Supply L) :
    ∃ U V c, Protect h i L U V c := by
  let A (k) := (L (.inr k)).toFinset
  let X := (L (.inl (x i))).toFinset
  let Y := (L (.inl (y i))).toFinset
  obtain ⟨V,sv,subv,_,r,ir,cr⟩ := two_rows A (rightArm h i)
    (right_size h i) X Y _ (s.1 _) (le_trans (by decide : 3 ≤ 5) (s.1 _))
    (s.2 (f h i)) s.2
  have large : 3 ≤ (Y \ V).card := by
    have := card_le_card_sdiff_add_card (s := Y) (t := V)
    have b : 5 ≤ Y.card := s.1 _
    omega
  obtain ⟨U,su,subu,wide,l,⟨il,cl⟩,agree⟩ := left_pick A _ _
    (left_size h i) (overlap h i) X _ _ (s.1 _) large (s.2 (e h i)) s.2 r
    (fun _ q => (cr _ q).1)
  let c := fun k => if k ∈ leftArm h i then l k else r k
  have left {k} (p : k ∈ leftArm h i) : c k = l k := if_pos p
  have right {k} (p : k ∈ rightArm h i) : c k = r k := by
    unfold c
    split
    next t => exact agree _ (mem_inter.mpr ⟨t,p⟩)
    rfl
  refine ⟨U,V,c,su,sv,subu,subv,wide,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro k hk j hj eq
    rw [left hk,left hj] at eq
    exact il hk hj eq
  · intro k hk; rw [left hk]; exact cl _ hk
  · intro k hk j hj eq
    rw [right hk,right hj] at eq
    exact ir hk hj eq
  · intro k hk; rw [right hk]; exact cr _ hk

end MathPapers.Combinatorics.BKWMixedHoldReserve
