import MathPapers.Combinatorics.BKWCrownMulti
import Mathlib.Combinatorics.Hall.Finite

/-! A Hall extension for a block with one external item missing one neighbour. -/
namespace MathPapers.Combinatorics.BKWCrownBundleHall
open Finset
variable {I : Type} [DecidableEq I]

theorem near_full (B : Finset I) (P : I → Finset ℕ) {x y : I} (hx : x ∈ B) (hy : y ∈ B)
    (room : ∀ i ∈ B, B.card ≤ (P i).card + 1)
    (wide : B.card ≤ (P x ∪ P y).card) :
    ∃ f : I → ℕ, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ P i := by
  let F : ↥B → Finset ℕ := fun i => P i.val
  have hall (A : Finset ↥B) : A.card ≤ (A.biUnion F).card := by
    rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    by_cases h : A=univ
    · subst A
      rw [card_univ,Fintype.card_coe]
      refine wide.trans (card_le_card ?_)
      intro t ht
      rcases mem_union.mp ht with h|h
      · exact mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,h⟩
      · exact mem_biUnion.mpr ⟨⟨y,hy⟩,mem_univ _,h⟩
    have le : A.card < B.card := by
      simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A,h⟩)
    have sub : P a.val ⊆ A.biUnion F := fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
    exact le_trans (by have := room a.val a.property; omega) (card_le_card sub)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let f (i : I) := if h : i ∈ B then g ⟨i,h⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    have a : i ∈ B := hi
    have b : j ∈ B := hj
    exact congrArg Subtype.val (inj (show g ⟨i,a⟩ = g ⟨j,b⟩ by simpa [f,a,b] using eq))
  · intro i hi
    simpa [f,hi,F] using mem ⟨i,hi⟩

theorem choose_extra (X Y R : Finset ℕ) (k) (x : k ≤ X.card) (y : k ≤ Y.card+1) (two : 2 ≤ R.card) :
    ∃ c ∈ R, k ≤ (X.erase c ∪ Y).card := by
  by_cases large : k ≤ Y.card
  · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨c,hc,large.trans (card_le_card subset_union_right)⟩
  have sub : ¬ X ⊆ Y := fun h => large (x.trans (card_le_card h))
  obtain ⟨a,ha,miss⟩ := not_subset.mp sub
  have non : 0 < (R.erase a).card := by rw [card_erase_eq_ite]; split <;> omega
  obtain ⟨c,hc⟩ := card_pos.mp non
  have saved : insert a Y ⊆ X.erase c ∪ Y := by
    refine insert_subset ?_ subset_union_right
    exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc).1.symm,ha⟩)
  have size := card_le_card saved
  rw [card_insert_of_not_mem miss] at size
  by_cases tight : Y.card+1 = k
  · exact ⟨c,(mem_erase.mp hc).2,tight ▸ size⟩
  exact False.elim (by omega)

theorem reserve (B : Finset I) (P : I → Finset ℕ) {x y t : I}
    (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (ht : t ∉ B)
    (room : ∀ i ∈ B, i ≠ y → B.card ≤ (P i).card)
    (exception : B.card ≤ (P y).card+1) (two : 2 ≤ (P t).card) :
    ∃ f : I → ℕ, (∀ i ∈ insert t B, f i ∈ P i) ∧ Set.InjOn f B ∧
      ∀ i ∈ B, i ≠ y → f i ≠ f t := by
  obtain ⟨c,hc,wide⟩ := choose_extra (P x) (P y) (P t) B.card (room x hx ne) exception two
  let Q (i : I) := if i=y then P i else (P i).erase c
  have large (i) (hi : i ∈ B) : B.card ≤ (Q i).card+1 := by
    by_cases h : i=y
    · subst i; simpa [Q] using exception
    rw [show Q i = (P i).erase c by simp [Q,h],card_erase_eq_ite]
    have := room i hi h
    split <;> omega
  obtain ⟨g,inj,mem⟩ := near_full B Q hx hy large (by simpa [Q,ne] using wide)
  let f (i : I) := if i=t then c else g i
  have old {i} (hi : i ∈ B) : f i = g i := if_neg (by rintro rfl; contradiction)
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|a
    · simpa [f] using hc
    rw [old a]
    have h := mem i a
    unfold Q at h
    split at h
    · exact h
    · exact mem_of_mem_erase h
  · intro i hi j hj eq
    rw [old hi,old hj] at eq
    exact inj hi hj eq
  · intro i hi h
    rw [old hi,show f t = c by simp [f]]
    exact (mem_erase.mp (show g i ∈ (P i).erase c by simpa [Q,h] using mem i hi)).1

end MathPapers.Combinatorics.BKWCrownBundleHall
