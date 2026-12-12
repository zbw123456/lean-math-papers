import MathPapers.Combinatorics.BKWCrownWeights

/-! The exact top coefficient of the crown is the signed count of idempotent
Latin squares times the number of relabellings of the five colours. -/
namespace MathPapers.Combinatorics.BKWCrownCoefficient

open Finset Equiv BKWCrownLatin BKWCrownGrid BKWCrownPolynomial BKWCrownWeights

theorem good_sum : (∑ c : Coloring, score c) = ∑ c : {c : Coloring // Good c}, score c.val := by
  classical
  calc _ = ∑ c : Coloring, if Good c then score c else 0 := by
              apply sum_congr rfl; intro c _
              by_cases h : Good c <;> simp [h,unused c]
       _ = _ := by
            rw [←Finset.sum_filter,Finset.sum_subtype (p := Good) _ (fun _ => by simp)]

theorem coefficient_by_sign :
    poly.coeff target = (∑ a : Idempotent, (squareSign a : ℤ)) * 120 := by
  classical
  have colored : (∑ c : Coloring, score c) = (∑ a : Idempotent, (squareSign a : ℤ)) * 120 * 24^30 := by
    rw [good_sum,←gridEquiv.symm.sum_comp (fun c => score c.val),Fintype.sum_prod_type]
    change (∑ d : Perm I, ∑ a : Idempotent, score (paint d a)) = _
    simp only [paint_score,←sum_mul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,show Nat.factorial 5 = 120 by decide,Nat.cast_ofNat]
    ring
  have h := extract.symm.trans colored
  exact mul_right_cancel₀ (by decide : (24:ℤ)^30 ≠ 0) h

end MathPapers.Combinatorics.BKWCrownCoefficient
