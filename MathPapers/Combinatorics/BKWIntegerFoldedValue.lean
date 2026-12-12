import MathPapers.Combinatorics.BKWIntegerFoldedSlices
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Exact integer coefficient of the folded polynomial at every positive order.
The canonical ordering contributes the same sign in every nonterminal slice. -/
namespace MathPapers.Combinatorics.BKWIntegerFoldedValue

open Finset MvPolynomial BKWPrimeFoldedRanks BKWPrimeFoldedTerms BKWPrimeFoldedOffsets BKWIntegerFoldedSlices
open scoped BigOperators

noncomputable def polynomial {n : ℕ} (f : Equiv.Perm (Fin n)) : MvPolynomial (Slot n) ℤ :=
  clique (row n) * clique (col f) * (X right-X left)^(n+1)

theorem binomial_form {n : ℕ} (f : Equiv.Perm (Fin n)) :
    polynomial f = ∑ k ∈ range (n+2), C ((-1:ℤ)^k * (n+1).choose k) * slice f k := by
  classical
  rw [polynomial,sub_eq_add_neg,add_comm (X right),add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_eq_neg_one_mul (X left : MvPolynomial (Slot n) ℤ),mul_pow]
  simp only [slice,map_mul,map_pow,map_neg,map_one,map_natCast]
  ring

theorem truncated (n : ℕ) :
    (∑ k ∈ range (n+1), (-1:ℤ)^k * (n+1).choose k) = (-1:ℤ)^(n+2) := by
  have h := add_pow (-1:ℤ) 1 (n+1)
  simp only [neg_add_cancel,zero_pow (Nat.succ_ne_zero n),one_pow,mul_one] at h
  rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,mul_one] at h
  rw [pow_succ]
  omega

theorem exact_coefficient {n : ℕ} (f : Equiv.Perm (Fin n)) :
    (polynomial f).coeff (target n) = (-1:ℤ)^(n+2) * ((n.factorial:ℤ)* weight f) := by
  classical
  rw [binomial_form,coeff_sum,Finset.sum_range_succ,coeff_C_mul,terminal,mul_zero,add_zero]
  simp only [coeff_C_mul]
  rw [←truncated,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coefficient_slice (⟨k,Finset.mem_range.mp hk⟩ : Fin (n+1)) f]

theorem standard (n : ℕ) :
    (polynomial (Fin.revPerm (n:=n))).coeff (target n) = (-1:ℤ)^(n+2) * (n.factorial:ℤ) := by
  rw [exact_coefficient,weight,canonical_sign]
  simp

theorem nonzero {n : ℕ} (f : Equiv.Perm (Fin n)) : (polynomial f).coeff (target n)≠0 := by
  rw [exact_coefficient]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (by exact_mod_cast n.factorial_ne_zero) (Units.ne_zero _))

theorem smaller_modulus {n m : ℕ} (f : Equiv.Perm (Fin n)) (pos : 0<m) (small : m≤n) :
    (((polynomial f).coeff (target n) : ℤ) : ZMod m)=0 := by
  have zero : (n.factorial : ZMod m)=0 :=
    (CharP.cast_eq_zero_iff (ZMod m) m n.factorial).2 (Nat.dvd_factorial pos small)
  rw [exact_coefficient]
  push_cast
  rw [zero,zero_mul,mul_zero]

theorem proper_divisor {N m : ℕ} (positive : 0<N) (divides : m∣N) (proper : m≠N)
    (f : Equiv.Perm (Fin (N-1))) : (((polynomial f).coeff (target (N-1)) : ℤ) : ZMod m)=0 := by
  have pos := Nat.pos_of_dvd_of_pos divides positive
  have le := Nat.le_of_dvd positive divides
  exact smaller_modulus f pos (by omega)

theorem prime_power {p k : ℕ} (prime : Nat.Prime p) (hk : 2≤k)
    (f : Equiv.Perm (Fin (p^k-1))) : (((polynomial f).coeff (target (p^k-1)) : ℤ) : ZMod p)=0 := by
  have lower : p^2≤p^k := Nat.pow_le_pow_right prime.pos hk
  have mul := Nat.mul_le_mul_right p prime.two_le
  rw [pow_two] at lower
  exact smaller_modulus f prime.pos (by omega)

end MathPapers.Combinatorics.BKWIntegerFoldedValue
