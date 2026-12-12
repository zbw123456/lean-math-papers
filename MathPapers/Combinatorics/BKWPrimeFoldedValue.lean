import MathPapers.Combinatorics.BKWPrimeFoldedTerms
import MathPapers.Combinatorics.BKWPrimeFoldedCount
import MathPapers.Combinatorics.BKWPrimeFoldedOffsets
import Mathlib.NumberTheory.Wilson

/-! The seven-variable calculation at prime 5 extends to p+2 variables at
every prime p. This result is solely about the folded polynomial. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedValue

open Finset MvPolynomial BKWPrimeFoldedRanks BKWPrimeFoldedTerms BKWPrimeFoldedCount BKWPrimeFoldedOffsets
open scoped BigOperators

local instance {n : ℕ} (q : P n) : Decidable (good q) :=
  inferInstanceAs (Decidable ((q 0).val=n+1 ∧ (q 1).val=n))

def weight {n : ℕ} (f : Equiv.Perm (Fin n)) : ZMod (n+1) :=
  ((((value n).sign * (place f).sign : ℤˣ) : ℤ) : ZMod (n+1))

theorem partner_weight {n : ℕ} (f : Equiv.Perm (Fin n)) (q : P n) :
    sign q * sign (partner f q) = weight f := by
  have eq : q.sign * (partner f q).sign = (value n).sign * (place f).sign := by
    rw [partner,Equiv.Perm.sign_trans,Equiv.Perm.sign_trans]
    calc
      _ = ((value n).sign * (place f).sign) * (q.sign*q.sign) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self,mul_one]
  simpa only [sign,weight,Units.val_mul,Int.cast_mul] using congrArg (fun x : ℤˣ => ((x : ℤ) : ZMod (n+1))) eq

theorem weight_squared {n : ℕ} (f : Equiv.Perm (Fin n)) : weight f * weight f = 1 := by
  have eq := Int.units_mul_self ((value n).sign * (place f).sign)
  simpa only [weight,Units.val_mul,Int.cast_mul,Units.val_one,Int.cast_one] using
    congrArg (fun x : ℤˣ => ((x : ℤ) : ZMod (n+1))) eq

theorem column_sum {n : ℕ} (f : Equiv.Perm (Fin n)) (q : P n) :
    (∑ r : P n, if powers f q r right = target n then sign q * sign r else 0) = if good q then weight f else 0 := by
  classical
  by_cases ok : good q
  · rw [if_pos ok,Finset.sum_eq_single (partner f q),if_pos ((powers_iff ..).2 (partner_compatible f q ok)),partner_weight]
    · intro r _ ne
      apply if_neg
      intro h
      exact ne (column_unique ((powers_iff ..).1 h) (partner_compatible f q ok))
    · simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro r _
    apply if_neg
    exact fun h => ok (good_of_compatible ((powers_iff ..).1 h))

theorem coefficient_factorial {n : ℕ} [Fact (Nat.Prime (n+1))] (f : Equiv.Perm (Fin n)) :
    (folded f).coeff (target n) = (n.factorial:ZMod (n+1)) * weight f := by
  classical
  rw [coefficient_sum]
  simp only [column_sum]
  have count := congrArg (fun z : ℕ => (z : ZMod (n+1))) (count_rows n)
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at count
  rw [←count,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp

theorem coefficient_nonzero {n : ℕ} [Fact (Nat.Prime (n+1))] (f : Equiv.Perm (Fin n)) :
    (folded f).coeff (target n) ≠ 0 := by
  rw [coefficient_factorial]
  have w : weight f≠0 := by
    intro eq
    have impossible := weight_squared f
    rw [eq,zero_mul] at impossible
    exact zero_ne_one impossible
  have fac : (n.factorial:ZMod (n+1))= -1 := by simpa using ZMod.wilsons_lemma (n+1)
  rw [fac]
  exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) w

theorem reversed_coefficient (n : ℕ) [Fact (Nat.Prime (n+1))] :
    (folded (Fin.revPerm (n:=n))).coeff (target n) = -1 := by
  rw [coefficient_factorial,weight,canonical_sign]
  simpa using ZMod.wilsons_lemma (n+1)

theorem prime_coefficient {p : ℕ} (prime : Nat.Prime p) :
    (folded (Fin.revPerm (n:=p-1))).coeff (target (p-1)) = -1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
  letI : Fact (Nat.Prime (n+1)) := ⟨prime⟩
  simpa using reversed_coefficient n

end MathPapers.Combinatorics.BKWPrimeFoldedValue
