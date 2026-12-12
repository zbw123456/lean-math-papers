import MathPapers.Combinatorics.BKWMixedCornerReduction

/-! Synchronise two double bundles at a common neighbour. -/
namespace MathPapers.Combinatorics.BKWMixedForkChoice
open Finset BKWMixedChainChoice BKWMixedCornerBlock BKWMixedCornerHall
variable {I : Type} [DecidableEq I]

theorem strong (B : Finset I) (P : I → Finset ℕ) {x y : I}
    (r : BKWMixedChainChoice.Room B P x y false) (R : Finset ℕ) (many : 3 ≤ R.card) :
    ∃ z ∈ R, ∀ t, ∃ f, Pick B P x t f ∧ f y ≠ z := by
  obtain ⟨z,hz,wide⟩ := BKWMixedChainHall.protect (P x) (P y) R
    (r.2.2.2.2.1 x r.2.1) r.2.2.2.2.2.1 many
  refine ⟨z,hz,?_⟩
  intro t
  have a : 4 ≤ ((P y).erase z).card :=
    le_trans (Nat.sub_le_sub_right r.2.2.2.2.2.1 1) (pred_card_le_card_erase ..)
  have b : 3 ≤ (((P y).erase z).erase t).card :=
    le_trans (Nat.sub_le_sub_right a 1) (pred_card_le_card_erase ..)
  obtain ⟨f,pick,_,mem⟩ := BKWMixedChainChoice.choose B P false r t 0 _ b
    (by intro i h; exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_of_mem_erase (mem_of_mem_erase h)⟩)
    (wide t)
  exact ⟨f,pick,(mem_erase.mp (mem_of_mem_erase mem)).1⟩

theorem weak (B : Finset I) (P : I → Finset ℕ) {x y : I}
    (r : BKWMixedChainChoice.Room B P x y false) (R : Finset ℕ) (many : 3 ≤ R.card)
    (z : ℕ) : ∃ t ∈ R, t ≠ z ∧ ∃ f, Pick B P x t f ∧ f y ≠ z := by
  let Q (i) := if i = y then (P i).erase z else P i
  have q : BKWMixedCornerHall.Room B Q x y := by
    refine ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,?_,?_⟩
    · intro i hi
      by_cases eq : i = y
      · subst i
        simp only [Q,if_true]
        exact le_trans (by decide : 3 ≤ 4) (le_trans (Nat.sub_le_sub_right r.2.2.2.2.2.1 1)
          (pred_card_le_card_erase ..))
      simpa [Q,eq] using r.2.2.2.2.1 i hi
    · simp only [Q,if_true]
      exact le_trans (Nat.sub_le_sub_right r.2.2.2.2.2.1 1) (pred_card_le_card_erase ..)
  obtain ⟨t,ht,f,inj,mem⟩ := BKWMixedCornerBlock.two B Q q (R.erase z)
    (le_trans (Nat.sub_le_sub_right many 1) (pred_card_le_card_erase ..))
  have sub (i) (hi : i ∈ B) : f i ∈ Q i := by
    have h := mem i hi
    unfold after at h
    split at h
    · exact h
    exact mem_of_mem_erase h
  refine ⟨t,mem_of_mem_erase ht,(mem_erase.mp ht).1,f,⟨inj,?_,?_⟩,?_⟩
  · intro i hi
    have h := sub i hi
    unfold Q at h
    split at h
    · exact mem_of_mem_erase h
    exact h
  · intro i hi ne
    have h := mem i hi
    rw [after,if_neg ne] at h
    exact (mem_erase.mp h).1
  · have h := sub y r.2.2.1
    simp only [Q,if_true] at h
    exact (mem_erase.mp h).1

theorem sync (B C : Finset I) (P : I → Finset ℕ) {x y u v : I}
    (a : BKWMixedChainChoice.Room B P x y false) (b : BKWMixedChainChoice.Room C P u v false)
    (R S T : Finset ℕ) (r : 3 ≤ R.card) (s : 3 ≤ S.card) (t : 3 ≤ T.card) :
    ∃ z ∈ R, ∃ p ∈ S, ∃ q ∈ T, ∃ f g, Pick B P x p f ∧ Pick C P u q g ∧
      f y ≠ z ∧ g v ≠ z ∧ p ≠ z ∧ q ≠ z ∧ p ≠ q := by
  obtain ⟨z,hz,h⟩ := strong B P a R r
  obtain ⟨q,hq,qz,g,bg,gv⟩ := weak C P b T t z
  obtain ⟨p,hp,miss⟩ := exists_mem_not_mem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two : ({z,q} : Finset ℕ).card ≤ 2) s)
  obtain ⟨f,af,fy⟩ := h p
  simp at miss
  exact ⟨z,hz,p,hp,q,hq,f,g,af,bg,fy,gv,miss.1,qz,miss.2⟩

end MathPapers.Combinatorics.BKWMixedForkChoice
