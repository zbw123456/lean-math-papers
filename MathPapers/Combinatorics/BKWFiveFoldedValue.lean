import MathPapers.Combinatorics.BKWFiveFoldedPermutations
import Mathlib.GroupTheory.Perm.Fin

/-! Twenty-four row permutations survive. Each has one compatible column and
contributes one in characteristic five. -/
namespace MathPapers.Combinatorics.BKWFiveFoldedValue

open Finset MvPolynomial BKWFiveFolded BKWFiveFoldedTerms BKWFiveFoldedPermutations Equiv
open scoped BigOperators

local instance (q : P) : Decidable (good q) :=
  inferInstanceAs (Decidable (q 0 = 5 ∧ q 1 = 4))

theorem column_sum (q : P) :
    (∑ p : P, if powers q p 1 = target then sign q * sign p else 0) = if good q then 1 else 0 := by
  classical
  by_cases ok : good q
  · rw [if_pos ok,Finset.sum_eq_single (partner q),if_pos (partner_powers q ok),partner_sign]
    · intro p _ ne
      apply if_neg
      intro hit
      exact ne (column_unique hit (partner_powers q ok))
    · simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro p _
    apply if_neg
    exact fun hit => ok (good_of_powers q p hit)

theorem split_perm {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Perm (Fin (n+1)) → A) :
    ∑ p, f p = ∑ a : Fin (n+1), ∑ q : Perm (Fin n), f (Perm.decomposeFin.symm (a,q)) := by
  rw [←Equiv.sum_comp Perm.decomposeFin.symm f,Fintype.sum_prod_type]

theorem after_five (q : Perm (Fin 5)) : good (Perm.decomposeFin.symm (5,q)) ↔ q 0=3 := by
  unfold good
  simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_one,true_and]
  generalize q 0 = j
  fin_cases j <;> decide

theorem count_rows : (∑ q : P, if good q then (1:ℕ) else 0) = 24 := by
  classical
  rw [split_perm 5,Finset.sum_eq_single (5 : Fin 6)]
  · simp only [after_five]
    rw [split_perm 4]
    simp [Fintype.card_perm,Nat.factorial]
  · intro a _ ne
    apply Finset.sum_eq_zero
    intro p _
    apply if_neg
    intro ok
    exact ne (by simpa only [Perm.decomposeFin_symm_apply_zero] using ok.1)
  · simp

theorem coefficient : folded.coeff target = 4 := by
  classical
  rw [coefficient_sum]
  simp only [column_sum]
  have count := congrArg (fun z : ℕ => (z : F)) count_rows
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at count
  exact count.trans (by decide)

end MathPapers.Combinatorics.BKWFiveFoldedValue
