import MathPapers.Combinatorics.BKWCrownMultiplier
import MathPapers.Combinatorics.BKWCrownPlusPower
import MathPapers.Combinatorics.BKWCrownExactPrime
import Mathlib.NumberTheory.Wilson

/-! The leading crown coefficient modulo the square of the prime, both
in prime order and one order higher. -/
namespace MathPapers.Combinatorics.BKWCrownResidue

open Finset BKWCrownMultiplier BKWCrownGeneralCoefficient BKWCrownGeneralPolynomial
  BKWCrownOrbit BKWCrownDiagonal BKWCrownExcess BKWCrownTransport
open scoped Classical
variable {n p : ℕ}

theorem finite_sum [Fact p.Prime] (odd : 2 < p) :
    (∑ a : Square p, ((parity a : ℤ) : ZMod p)) = -((-1 : ZMod p)^((p-1)/2)) := by
  have stable (s : Translations p) (a : Square p) :
      ((parity (s • a) : ℤ) : ZMod p) = ((parity a : ℤ) : ZMod p) := by
    change ((parity (move s.toAdd a) : ℤ) : ZMod p) = _
    rw [invariant]
  rw [fixed_weight (fun a : Square p => ((parity a : ℤ) : ZMod p)) stable]
  rw [←(correspondence p).symm.sum_comp (fun a : Invariant p => ((parity a.val : ℤ) : ZMod p))]
  change (∑ f : BKWCrownFunction.Complete p, ((parity (extend f) : ℤ) : ZMod p)) = _
  simp only [extend_weight odd]
  exact weight_sum odd

theorem prime_excess [Fact (n+1).Prime] (odd : 2 < n+1) :
    (excess n : ZMod (n+1)) = -((-1 : ZMod (n+1))^(n/2)) := by
  let e := Fintype.equivOfCardEq (α := Fin (n+1)) (β := ZMod (n+1)) (by simp)
  have h := finite_sum odd
  rw [←(transport e).sum_comp (fun b => ((parity b : ℤ) : ZMod (n+1)))] at h
  simpa only [transport_sign,excess,Int.cast_sum] using h

theorem plus_excess [Fact p.Prime] (odd : 2 < p) :
    (excess p : ZMod p) = (-1 : ZMod p)^((p-1)/2) := by
  rw [BKWCrownPlusLists.residue odd,weight_sum odd,neg_neg]

theorem prime_quotient [Fact (n+1).Prime] (odd : 2 < n+1) :
    (BKWCrownExactPrime.quotient n : ZMod (n+1)) = 1 := by
  have fact : (n.factorial : ZMod (n+1)) = -1 := ZMod.wilsons_lemma (n+1)
  have unit : (-1 : ZMod (n+1))^(n/2) * (-1 : ZMod (n+1))^(n/2) = 1 := by
    rw [←mul_pow]
    simp
  simp only [BKWCrownExactPrime.quotient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,prime_excess odd,pair_count odd,pow_mul,ZMod.pow_card,fact]
  rw [mul_neg_one,neg_mul_neg,unit]

theorem plus_quotient [hp : Fact p.Prime] (odd : 2 < p) :
    (BKWCrownPlusPower.quotient p : ZMod p) = (-1 : ZMod p)^((p+1)/2) := by
  have hp2 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have even : (-1 : ZMod p)^(pairs p * (p+1)) = 1 := by
    rw [Nat.mul_comm,pow_mul,show p+1 = 2*((p+1)/2) by omega,pow_mul]
    simp
  simp only [BKWCrownPlusPower.quotient,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero (ZMod p) p,
    plus_excess odd,even,ZMod.wilsons_lemma,zero_add,one_mul]
  rw [show (p+1)/2 = (p-1)/2+1 by omega,pow_succ,mul_comm]

theorem lift_congruence (m : ℕ) {x y : ℤ} (h : (x : ZMod m) = (y : ZMod m)) :
    (m : ℤ)*x ≡ (m : ℤ)*y [ZMOD (m : ℤ)^2] := by
  rw [Int.modEq_iff_dvd,←mul_sub,pow_two]
  exact mul_dvd_mul_left _ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp h)

theorem prime_coefficient [Fact (n+1).Prime] (odd : 2 < n+1) :
    (poly n).coeff (target n) ≡ ↑(n+1 : ℕ) [ZMOD (↑(n+1 : ℕ) : ℤ)^2] := by
  rw [BKWCrownExactPrime.factor]
  simpa only [mul_one] using lift_congruence (n+1) (x := BKWCrownExactPrime.quotient n)
    (y := 1) (by rw [prime_quotient odd,Int.cast_one])

theorem plus_coefficient [Fact p.Prime] (odd : 2 < p) :
    (poly p).coeff (target p) ≡ (p : ℤ)*(-1)^((p+1)/2) [ZMOD (p : ℤ)^2] := by
  rw [BKWCrownPlusPower.factor odd]
  apply lift_congruence
  rw [plus_quotient odd,Int.cast_pow,Int.cast_neg,Int.cast_one]

end MathPapers.Combinatorics.BKWCrownResidue
