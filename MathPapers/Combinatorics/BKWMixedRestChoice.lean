import MathPapers.Combinatorics.BKWMixedRestSet

namespace MathPapers.Combinatorics.BKWMixedRestChoice
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestSet

def Ready (h : Setting G b) (P : Item n m → Finset ℕ) (r : Idx G b → ℕ)
    (C : Fin n → ℕ) :=
  (∀ a ∈ rest h, C a ∈ P (.inl a)) ∧
  (∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c) ∧
  ∀ a ∈ rest h, ∀ j, linked G a (z h j) → C a ≠ r j

theorem choose (h : Setting G b) (light : Light h) (P : Item n m → Finset ℕ)
    (room : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) (r : Idx G b → ℕ) :
    ∃ C, Ready h P r C := by
  have early (a) : ∃ t : ℕ, a ∈ rest h → b a = false → t ∈ P (.inl a) ∧
      ∀ j, linked G a (z h j) → t ≠ r j := by
    by_cases q : a ∈ rest h ∧ b a = false
    · obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card
        (show ((nearZ h a).image r).card < (P (.inl a)).card from
          lt_of_le_of_lt (card_image_le.trans ((light a q.1).1 q.2)) (room a q.1))
      exact ⟨t,fun _ _ => ⟨ht,fun j l eq =>
        out (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,l⟩,eq.symm⟩)⟩⟩
    exact ⟨0,fun p a => (q ⟨p,a⟩).elim⟩
  choose L hl using early
  have late (a) : ∃ t : ℕ, a ∈ rest h → b a = true → t ∈ P (.inl a) ∧
      ∀ c ∈ rest h, linked G a c → t ≠ L c := by
    by_cases q : a ∈ rest h ∧ b a = true
    · obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card
        (show ((nearHigh h a).image L).card < (P (.inl a)).card from
          lt_of_le_of_lt (card_image_le.trans ((light a q.1).2 q.2)) (room a q.1))
      exact ⟨t,fun _ _ => ⟨ht,fun c p l eq => out (mem_image.mpr ⟨c,mem_filter.mpr ⟨p,l⟩,eq.symm⟩)⟩⟩
    exact ⟨0,fun p a => (q ⟨p,a⟩).elim⟩
  choose R hr using late
  let C (a) := if b a then R a else L a
  refine ⟨C,?_,?_,?_⟩
  · intro a ha
    cases t : b a
    · simpa [C,t] using (hl a ha t).1
    · simpa [C,t] using (hr a ha t).1
  · intro a ha c hc q
    have neq := h.side _ (mem_univ _) _ (mem_univ _) q
    cases s : b a <;> cases t : b c
    · exact (neq (s.trans t.symm)).elim
    · simpa [C,s,t] using ((hr c hc t).2 a ha (swap G q)).symm
    · simpa [C,s,t] using (hr a ha s).2 c hc q
    · exact (neq (s.trans t.symm)).elim
  · intro a ha j q
    have neq := h.side _ (mem_univ _) _ (mem_univ _) q
    have t : b a = false := by
      rw [(colors h j).2.2.1] at neq
      cases s : b a <;> simp [s] at neq ⊢
    simpa [C,t] using (hl a ha t).2 j q

theorem reserve (h : Setting G b) (i : Idx G b) (R : Finset ℕ) (size : 3 ≤ R.card)
    (r : Idx G b → ℕ) (C : Fin n → ℕ) :
    ∃ t ∈ R, (∀ j, linked G (w h i) (z h j) → t ≠ r j) ∧
      ∀ a ∈ rest h, linked G (w h i) a → t ≠ C a := by
  let F : Fin n → ℕ := Function.extend (z h) r C
  have center (j) : F (z h j) = r j := (inject_z h).extend_apply r C j
  have outside (a) (ha : a ∈ rest h) : F a = C a := by
    have out : ¬ ∃ j, z h j = a := by
      rintro ⟨j,rfl⟩
      exact ((BKWMixedRestSet.member h).mp ha).2 (in_cover h j (by simp [points]))
    exact Function.extend_apply' _ _ _ out
  let A := (nbr G univ (w h i)).erase (y i)
  have hy : y i ∈ nbr G univ (w h i) :=
    mem_filter.mpr ⟨mem_univ _,swap G (center_link G (second h i))⟩
  have sz : A.card ≤ 2 := by
    have le : (nbr G univ (w h i)).card ≤ 3 :=
      (BKWThresholdAlternating.few G (w h i)).trans (degrees h i).2.2.2.le
    unfold A
    rw [card_erase_of_mem hy]
    omega
  obtain ⟨t,ht,miss⟩ := exists_mem_not_mem_of_card_lt_card
    (show (A.image F).card < R.card from lt_of_le_of_lt (card_image_le.trans sz) size)
  refine ⟨t,ht,?_,?_⟩
  · intro j q eq
    exact miss (mem_image.mpr ⟨_,mem_erase.mpr ⟨(disjoint_yz h i j).symm,
      mem_filter.mpr ⟨mem_univ _,q⟩⟩,(center j).trans eq.symm⟩)
  · intro a ha q eq
    have ne : a ≠ y i := by
      rintro rfl
      exact ((BKWMixedRestSet.member h).mp ha).2 (in_cover h i (by simp [points]))
    exact miss (mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,q⟩⟩,
      (outside a ha).trans eq.symm⟩)

end MathPapers.Combinatorics.BKWMixedRestChoice
