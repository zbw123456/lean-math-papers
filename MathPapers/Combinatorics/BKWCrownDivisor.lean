import MathPapers.Combinatorics.BKWCrownDivisorCancel
import MathPapers.Combinatorics.BKWCrownDivisorThree
import MathPapers.Combinatorics.BKWCrownResidue
import MathPapers.Combinatorics.BKWCrownBoundary

/-! Exact classification for all primes at most the order of the crown.
The only small exception is prime two in order two. -/
namespace MathPapers.Combinatorics.BKWCrownDivisor

open BKWCrownGeneralCoefficient BKWCrownGeneralPolynomial
variable {n p : ℕ} [hp : Fact p.Prime]

theorem square_of_excess (bound : p ≤ n+1) (d : (p : ℤ) ∣ excess n) :
    (p : ℤ)^2 ∣ (poly n).coeff (target n) := by
  have fact : (p : ℤ) ∣ ((n+1).factorial : ℤ) := by
    exact_mod_cast Nat.dvd_factorial hp.out.pos bound
  rw [BKWCrownExact.exact_coefficient,pow_two]
  exact mul_dvd_mul (dvd_mul_of_dvd_right fact _) d

theorem square_of_gap (gap : p+2 ≤ n+1) : (p : ℤ)^2 ∣ (poly n).coeff (target n) :=
  square_of_excess (by omega) (BKWCrownDivisorCancel.excess_dvd gap)

theorem necessary (bound : p ≤ n+1) (d : (p : ℤ)^2 ∣ (poly n).coeff (target n)) :
    p+2 ≤ n+1 ∨ (p=2 ∧ n+1=2) := by
  have le := hp.out.two_le
  by_cases odd : 2 < p
  · have cases : p=n+1 ∨ n=p ∨ p+2 ≤ n+1 := by omega
    rcases cases with rfl|rfl|gap
    · exact ((BKWCrownExactPrime.exact_power odd).2 d).elim
    · exact ((BKWCrownPlusPower.exact_power odd).2 d).elim
    · exact Or.inl gap
  · obtain rfl : p=2 := by omega
    by_cases three : n=2
    · subst n
      rw [BKWCrownDivisorThree.coefficient] at d
      exact ((show ¬(↑(2 : ℕ) : ℤ)^2 ∣ -6 by decide) d).elim
    · omega

theorem sufficient (h : p+2 ≤ n+1 ∨ (p=2 ∧ n+1=2)) : (p : ℤ) ∣ excess n := by
  rcases h with gap|⟨_,two⟩
  · exact BKWCrownDivisorCancel.excess_dvd gap
  · obtain rfl : n=1 := by omega
    rw [BKWCrownBoundary.excess_two]
    exact dvd_zero _

theorem signed_iff (bound : p ≤ n+1) :
    (p : ℤ) ∣ excess n ↔ p+2 ≤ n+1 ∨ (p=2 ∧ n+1=2) :=
  ⟨fun d => necessary bound (square_of_excess bound d),sufficient⟩

theorem square_iff (bound : p ≤ n+1) :
    (p : ℤ)^2 ∣ (poly n).coeff (target n) ↔ p+2 ≤ n+1 ∨ (p=2 ∧ n+1=2) :=
  ⟨necessary bound,fun h => square_of_excess bound (sufficient h)⟩

theorem square_iff_signed (bound : p ≤ n+1) :
    (p : ℤ)^2 ∣ (poly n).coeff (target n) ↔ (p : ℤ) ∣ excess n :=
  (square_iff bound).trans (signed_iff bound).symm

def remainder (p m : ℕ) : ℤ :=
  if p=2 then (if m=3 then 2 else 0)
  else if m=p then p else if m=p+1 then (p : ℤ)*(-1)^((p+1)/2) else 0

theorem residue (bound : p ≤ n+1) :
    (poly n).coeff (target n) ≡ remainder p (n+1) [ZMOD (p : ℤ)^2] := by
  have le := hp.out.two_le
  by_cases gap : p+2 ≤ n+1
  · have eq : remainder p (n+1) = 0 := by unfold remainder; split_ifs <;> first | rfl | omega
    rw [eq,Int.modEq_iff_dvd,zero_sub,dvd_neg]
    exact square_of_gap gap
  by_cases two : p=2
  · subst p
    have low : n=1 ∨ n=2 := by omega
    rcases low with rfl|rfl
    · rw [BKWCrownBoundary.coefficient_two]
      decide
    · rw [BKWCrownDivisorThree.coefficient]
      decide
  have odd : 2 < p := by omega
  have cases : p=n+1 ∨ n=p := by omega
  rcases cases with rfl|rfl
  · rw [remainder,if_neg two,if_pos rfl]
    exact BKWCrownResidue.prime_coefficient odd
  · rw [remainder,if_neg two,if_neg (by omega : n+1 ≠ n),if_pos rfl]
    exact BKWCrownResidue.plus_coefficient odd

end MathPapers.Combinatorics.BKWCrownDivisor
