import MathPapers.Combinatorics.BKWCrownExact
import Mathlib.Data.Nat.Prime.Factorial

/-! For every odd prime order p, the integer crown coefficient is divisible
by exactly one power of p. -/
namespace MathPapers.Combinatorics.BKWCrownExactPrime

open BKWCrownExact BKWCrownGeneralCoefficient BKWCrownGeneralPolynomial
  BKWCrownTransport BKWCrownExcess

variable {n : ℕ} [Fact (n+1).Prime]

theorem signed_sum (odd : 2 < n+1) : (excess n : ZMod (n+1)) ≠ 0 := by
  let e := Fintype.equivOfCardEq (α := Fin (n+1)) (β := ZMod (n+1)) (by simp)
  have h := excess_mod odd
  rw [←(transport e).sum_comp (fun b => ((parity b : ℤ) : ZMod (n+1)))] at h
  simpa only [transport_sign,excess,Int.cast_sum] using h

noncomputable def quotient (n : ℕ) : ℤ :=
  (-1)^(pairs n * (n+1)) * n.factorial * excess n

theorem factor (n : ℕ) : (poly n).coeff (target n) = ↑(n+1 : ℕ) * quotient n := by
  rw [exact_coefficient,quotient,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem quotient_nonzero (odd : 2 < n+1) : (quotient n : ZMod (n+1)) ≠ 0 := by
  have prime : Nat.Prime (n+1) := Fact.out
  have fac : (n.factorial : ZMod (n+1)) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff (ZMod (n+1)) (n+1),prime.dvd_factorial]
    exact Nat.not_succ_le_self n
  simp only [quotient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fac)
    (signed_sum odd)

theorem exact_power (odd : 2 < n+1) :
    (↑(n+1 : ℕ) : ℤ) ∣ (poly n).coeff (target n) ∧
    ¬ (↑(n+1 : ℕ) : ℤ)^2 ∣ (poly n).coeff (target n) := by
  refine ⟨⟨quotient n,factor n⟩,?_⟩
  rintro ⟨k,h⟩
  rw [factor,pow_two,mul_assoc] at h
  have nz : (↑(n+1 : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  have eq := mul_left_cancel₀ nz h
  apply quotient_nonzero odd
  rw [eq,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (ZMod (n+1)) (n+1),zero_mul]

theorem three :
    (3 : ℤ) ∣ (poly 2).coeff (target 2) ∧ ¬ (3 : ℤ)^2 ∣ (poly 2).coeff (target 2) := by
  letI : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
  exact exact_power (n := 2) (by decide)

theorem order_four : (poly 3).coeff (target 3) = 24 * excess 3 := by
  rw [exact_coefficient]
  congr 1

end MathPapers.Combinatorics.BKWCrownExactPrime
