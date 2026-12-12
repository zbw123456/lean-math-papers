import MathPapers.Combinatorics.BKWCrownPlusLists
import MathPapers.Combinatorics.BKWCrownExact
import Mathlib.Data.Nat.Prime.Factorial

/-! The coefficient in order p+1 also contains exactly one factor p. -/
namespace MathPapers.Combinatorics.BKWCrownPlusPower

open BKWCrownPlusLists BKWCrownGeneralCoefficient BKWCrownGeneralPolynomial
variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def quotient (n : ℕ) : ℤ :=
  (-1)^(pairs n * (n+1)) * ↑(n+1 : ℕ) * (n-1).factorial * excess n

omit hp in
theorem factor (odd : 2 < p) : (poly p).coeff (target p) = (p : ℤ) * quotient p := by
  have fac : p.factorial = p * (p-1).factorial := by
    have e := Nat.factorial_succ (p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at e
    exact e
  rw [BKWCrownExact.exact_coefficient,quotient,Nat.factorial_succ,fac,Nat.cast_mul,Nat.cast_mul]
  ring

theorem quotient_nonzero (odd : 2 < p) : (quotient p : ZMod p) ≠ 0 := by
  have fac : ((p-1).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff (ZMod p) p,hp.out.dvd_factorial]
    omega
  simp only [quotient,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero (ZMod p) p,zero_add,mul_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fac)
    (signed_mod odd)

theorem exact_power (odd : 2 < p) :
    (p : ℤ) ∣ (poly p).coeff (target p) ∧ ¬ (p : ℤ)^2 ∣ (poly p).coeff (target p) := by
  refine ⟨⟨quotient p,factor odd⟩,?_⟩
  rintro ⟨k,h⟩
  rw [factor odd,pow_two,mul_assoc] at h
  have eq := mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hp.out.ne_zero) h
  apply quotient_nonzero odd
  rw [eq,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (ZMod p) p,zero_mul]

end MathPapers.Combinatorics.BKWCrownPlusPower
