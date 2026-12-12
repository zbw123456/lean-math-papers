import Mathlib.Combinatorics.Hall.Finite
import MathPapers.Combinatorics.BKWCubicResidual

/-! The two missing-edge patterns. A matching in the complement gives the cube. -/
namespace MathPapers.Combinatorics.BKWCubicPatterns
open Finset
abbrev Four := Fin 4
abbrev Family := Four → Finset Four

def missing (cube : Bool) (i j : Four) : Bool :=
  if cube then decide (i=j) else
    decide (((i=0 ∨ i=1) ∧ j=3) ∨ (i=2 ∧ j=2) ∨ (i=3 ∧ (j=0 ∨ j=1)))

theorem symmetric (h) : ∀ i j, missing h i j = missing h j i := by cases h <;> decide

def trans (F : Family) (j : Four) := univ.filter (fun i => j ∈ F i)

@[simp]
theorem trans_mem (F : Family) (i j : Four) : i∈trans F j ↔ j∈F i := by simp [trans]

def twins (F : Family) := ∃ i j c, i≠j ∧ F i={c} ∧ F j={c}

def model (F : Family) := ∃ (h : Bool) (l r : Four → Four), Function.Injective l ∧ Function.Injective r ∧
  ∀ i j, missing h i j = true → r j ∈ F (l i)

theorem flip (F : Family) (ok : model (trans F)) : model F := by
  obtain ⟨h,l,r,li,ri,good⟩ := ok
  exact ⟨h,r,l,ri,li,fun i j bad => (trans_mem F _ _).mp (good j i ((symmetric h j i).trans bad))⟩

theorem matching (F : Family) (hall : ∀ S : Finset Four, S.card ≤ (S.biUnion F).card) : model F := by
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨true,id,f,Function.injective_id,inj,fun i j h => ?_⟩
  have eq : i=j := by simpa [missing] using h
  subst j; exact mem i

theorem hall_failure (F : Family) (row : ∀ i, (F i).Nonempty) (col : ∀ j, (trans F j).Nonempty)
    {S : Finset Four} (bad : (S.biUnion F).card < S.card) : twins F ∨ twins (trans F) := by
  let T := S.biUnion F
  have inside (i) (hi : i∈S) : F i ⊆ T := subset_biUnion_of_mem F hi
  have size : S.card ≤ 4 := S.card_le_univ
  have pos : 0 < T.card := by
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    exact card_pos.mpr ((row i).mono (inside i hi))
  have small : S.card < 4 := by
    by_contra! h
    have all : S=univ := eq_univ_of_card S (by simpa using Nat.le_antisymm size h)
    have full : T=univ := by
      apply eq_univ_of_forall
      intro c
      obtain ⟨i,hi⟩ := col c
      exact mem_biUnion.mpr ⟨i,by simp [all],(trans_mem ..).mp hi⟩
    change T.card < S.card at bad
    rw [full] at bad
    simp at bad
    omega
  by_cases two : S.card=2
  · have one : T.card=1 := by change T.card < _ at bad; omega
    obtain ⟨c,eq⟩ := card_eq_one.mp one
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have single (x) (hx : x∈S) : F x={c} := by
      apply eq_of_subset_of_card_le (eq ▸ inside x hx)
      simpa using card_pos.mpr (row x)
    exact Or.inl ⟨i,j,c,ne,single i hi,single j hj⟩
  · have three : S.card=3 := by change T.card < _ at bad; omega
    have one : Sᶜ.card=1 := by rw [card_compl,three]; decide
    obtain ⟨i,eq⟩ := card_eq_one.mp one
    have rest : 1 < Tᶜ.card := by rw [card_compl]; change 1 < 4-T.card; change T.card<_ at bad; omega
    obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp rest
    have single (j) (hj : j∈Tᶜ) : trans F j={i} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rw [←eq,mem_compl]
        exact fun h => (mem_compl.mp hj) (inside x h ((trans_mem ..).mp hx))
      · simpa using card_pos.mpr (col j)
    exact Or.inr ⟨c,d,i,ne,single c hc,single d hd⟩

end MathPapers.Combinatorics.BKWCubicPatterns
