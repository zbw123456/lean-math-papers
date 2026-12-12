import MathPapers.Combinatorics.BKWTensorDifference
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The last row of the integer Vandermonde adjugate yields a nonzero
integer weight at every grid point and kills every lower moment. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralMoment

open Matrix Finset

variable {n : ℕ}

def natural (i : Fin (n+1)) : ℤ := i.val

theorem natural_injective : Function.Injective (natural (n := n)) := by
  intro i j h
  exact Fin.ext (Int.ofNat_injective h)

noncomputable def weight (i : Fin (n+1)) : ℤ :=
  (vandermonde natural).adjugate (Fin.last n) i

noncomputable def lead (n : ℕ) : ℤ := (vandermonde (natural (n := n))).det

theorem lead_ne_zero (n : ℕ) : lead n ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr natural_injective

theorem weight_ne_zero (i : Fin (n+1)) : weight i ≠ 0 := by
  rw [weight,adjugate_fin_succ_eq_det_submatrix]
  have sub : (vandermonde natural).submatrix i.succAbove (Fin.last n).succAbove =
      vandermonde (fun j => natural (i.succAbove j)) := by
    ext j k
    simp [submatrix_apply, vandermonde_apply]
  rw [sub]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (det_vandermonde_ne_zero_iff.mpr (natural_injective.comp Fin.succAbove_right_injective))

theorem moment (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin (n+1), weight i * natural i ^ k) = if k=n then lead n else 0 := by
  let j : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ => A (Fin.last n) j)
    (adjugate_mul (vandermonde natural))
  change (∑ i : Fin (n+1), weight i * natural i ^ k) =
    (lead n • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)) (Fin.last n) j at h
  rw [h,smul_apply,one_apply,smul_eq_mul]
  simp [Fin.ext_iff,j,eq_comm]

end MathPapers.Combinatorics.BKWCrownGeneralMoment
