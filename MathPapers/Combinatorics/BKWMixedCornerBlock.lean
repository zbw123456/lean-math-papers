import MathPapers.Combinatorics.BKWMixedCornerHall

/-! Exact obstruction, including equality of the two residual endpoint lists after deletion. -/
namespace MathPapers.Combinatorics.BKWMixedCornerBlock
open Finset BKWMixedCornerHall
variable {I : Type} [DecidableEq I]

def Fill (B : Finset I) (P : I → Finset ℕ) (x : I) (R : Finset ℕ) :=
  ∃ t ∈ R, Match B (after P x t)

def Locked (B : Finset I) (P : I → Finset ℕ) (x y : I) (R : Finset ℕ) :=
  ∃ t, R = {t} ∧ t ∉ P x ∧ (P x).card = 3 ∧ P y = insert t (P x) ∧ ∀ i ∈ B, P i ⊆ P y

theorem two (B : Finset I) (P : I → Finset ℕ) {x y : I} (r : Room B P x y)
    (R : Finset ℕ) (many : 2 ≤ R.card) : Fill B P x R := by
  obtain ⟨four,hx,hy,ne,all,b⟩ := r
  obtain ⟨t,ht,wide⟩ := BKWCrownBundleHall.choose_extra (P y) (P x) R 4 b
    (by have := all x hx; omega) many
  refine ⟨t,ht,(criterion B P ⟨four,hx,hy,ne,all,b⟩ t).mpr (wide.trans (card_le_card ?_))⟩
  apply union_subset
  · exact fun _ h => mem_biUnion.mpr ⟨y,hy,by simpa [after,ne.symm] using h⟩
  · exact fun _ h => mem_biUnion.mpr ⟨x,hx,by simpa [after] using h⟩

theorem exact_failure (B : Finset I) (P : I → Finset ℕ) {x y : I} (r : Room B P x y)
    (R : Finset ℕ) (some : 1 ≤ R.card) : ¬ Fill B P x R ↔ Locked B P x y R := by
  have hx := r.2.1
  have hy := r.2.2.1
  have a := r.2.2.2.2.1 x hx
  have b := r.2.2.2.2.2
  constructor
  · intro no
    have low : ¬ 2 ≤ R.card := fun h => no (two B P r R h)
    obtain ⟨t,rfl⟩ := card_eq_one.mp (show R.card = 1 by omega)
    have fail : ¬ 4 ≤ (B.biUnion (after P x t)).card :=
      fun h => no ⟨t,mem_singleton_self _,(criterion B P r t).mpr h⟩
    have sub : P x ⊆ B.biUnion (after P x t) :=
      fun _ h => mem_biUnion.mpr ⟨x,hx,by simpa [after] using h⟩
    have eq := eq_of_subset_of_card_le sub (by omega)
    have size : (P x).card = 3 := by rw [←eq] at fail; omega
    have inc (i) (hi : i ∈ B) : P i ⊆ insert t (P x) := by
      intro z hz
      by_cases h : z=t
      · exact mem_insert.mpr (.inl h)
      refine mem_insert.mpr (.inr ?_)
      rw [eq]
      exact mem_biUnion.mpr ⟨i,hi,by unfold after; split <;> simp [h,hz]⟩
    have miss : t ∉ P x := by
      intro ht
      have := card_le_card (inc y hy)
      rw [insert_eq_of_mem ht] at this
      omega
    have same := eq_of_subset_of_card_le (inc y hy) (by rw [card_insert_of_not_mem miss,size]; exact b)
    exact ⟨t,rfl,miss,size,same,fun i hi => by rw [same]; exact inc i hi⟩
  · rintro ⟨t,rfl,_,size,same,inc⟩ ⟨u,hu,f⟩
    obtain rfl := mem_singleton.mp hu
    have narrow : B.biUnion (after P x u) ⊆ P x := by
      intro z hz
      obtain ⟨i,hi,q⟩ := mem_biUnion.mp hz
      unfold after at q
      split at q
      · subst i; exact q
      have h := inc i hi (mem_of_mem_erase q)
      rw [same] at h
      exact (mem_insert.mp h).resolve_left (mem_erase.mp q).1
    have := ((criterion B P r u).mp f).trans (card_le_card narrow)
    omega

end MathPapers.Combinatorics.BKWMixedCornerBlock
