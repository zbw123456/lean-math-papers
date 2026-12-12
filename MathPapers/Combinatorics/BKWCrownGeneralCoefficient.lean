import MathPapers.Combinatorics.BKWCrownGeneralWeights

/-! The integer coefficient is nonzero exactly when the row-column sign
has a nonzero sum over the idempotent Latin squares of the same order. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralCoefficient

open Finset Equiv BKWCrownTransport BKWCrownGeneralGrid BKWCrownGeneralPolynomial
  BKWCrownGeneralMoment BKWCrownGeneralWeights

variable {n : ℕ}

theorem good_sum (n : ℕ) :
    (∑ c : Coloring n, score c) = ∑ c : {c : Coloring n // Good c}, score c.val := by
  classical
  calc _ = ∑ c : Coloring n, if Good c then score c else 0 := by
              apply sum_congr rfl; intro c _
              by_cases h : Good c <;> simp [h,unused c]
       _ = _ := by
            rw [←Finset.sum_filter,Finset.sum_subtype (p := Good) _ (fun _ => by simp)]

noncomputable def excess (n : ℕ) : ℤ := ∑ a : Idempotent n, (BKWLatinSign.sign a.val : ℤ)

theorem weighted_identity (n : ℕ) :
    (poly n).coeff (target n) * (∏ _v : Cell n, lead n) =
      ((n+1).factorial : ℤ) * (excess n * scale n) := by
  classical
  rw [←extract, good_sum, ←(gridEquiv (n := n)).symm.sum_comp (fun c => score c.val),
      Fintype.sum_prod_type]
  change (∑ d : Perm (Fin (n+1)), ∑ a : Idempotent n, score (paint d a)) = _
  simp only [paint_score,←sum_mul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,excess,mul_assoc]

theorem coefficient_iff (n : ℕ) : (poly n).coeff (target n) ≠ 0 ↔ excess n ≠ 0 := by
  have lhs : (∏ _v : Cell n, lead n) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => lead_ne_zero n
  have fact : ((n+1).factorial : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero _)
  constructor
  · intro nonzero zero
    have h := mul_ne_zero nonzero lhs
    rw [weighted_identity, zero, zero_mul, mul_zero] at h
    exact h rfl
  · intro nonzero zero
    have h := mul_ne_zero fact (mul_ne_zero nonzero (scale_ne_zero n))
    rw [← weighted_identity, zero, zero_mul] at h
    exact h rfl

theorem coefficient [Fact (n+1).Prime] (odd : 2 < n+1) : (poly n).coeff (target n) ≠ 0 :=
  (coefficient_iff n).mpr (signed_count odd)

end MathPapers.Combinatorics.BKWCrownGeneralCoefficient
