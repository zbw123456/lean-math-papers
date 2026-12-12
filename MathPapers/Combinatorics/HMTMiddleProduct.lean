import MathPapers.Combinatorics.HMTPropertyB
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The exact rational product in HMT Corollary 1.2. Cast only after
checking every truncated subtraction and every positive denominator. -/
namespace MathPapers.Combinatorics.HMTMiddleProduct
open Finset HMTPropertyB
variable {M k : ℕ}

theorem balance (le : k ≤ M) :
    (2*M).choose M * M.descFactorial k = (2*M-k).choose (M-k) * (2*M).descFactorial k := by
  have count := Nat.choose_mul (show M ≤ 2*M by omega) le
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  calc _ = M.choose k * (2*M).choose M * k.factorial := by ring
       _ = ((2*M).choose k * (2*M-k).choose (M-k)) * k.factorial := by rw [←count]; ring
       _ = _ := by ring

theorem product_ratio (le : k ≤ M) :
    ((2*M).choose M : ℚ) / ((2*M-k).choose (M-k) : ℚ) =
      ∏ i ∈ range k, ((2*M-i : ℕ) : ℚ) / ((M-i : ℕ) : ℚ) := by
  have denom : 0 < (2*M-k).choose (M-k) := Nat.choose_pos (by omega)
  have falling : 0 < M.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos le)
  rw [prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,←Nat.descFactorial_eq_prod_range,←Nat.descFactorial_eq_prod_range]
  apply (div_eq_div_iff (by exact_mod_cast denom.ne') (by exact_mod_cast falling.ne')).2
  exact_mod_cast (balance le).trans (Nat.mul_comm ..)

def factor (M i : ℕ) : ℚ := 1 + (i : ℚ)/((2*M-2*i : ℕ) : ℚ)

theorem one_factor {i : ℕ} (less : i < M) :
    ((2*M-i : ℕ) : ℚ) / ((M-i : ℕ) : ℚ) = 2*factor M i := by
  have h : i ≤ 2*M := by omega
  have h' : 2*i ≤ 2*M := by omega
  have lifted : (i : ℚ) < M := by exact_mod_cast less
  have pos : (0 : ℚ) < (M : ℚ)-i := sub_pos.mpr lifted
  simp only [factor,Nat.cast_sub h,Nat.cast_sub less.le,Nat.cast_sub h',Nat.cast_mul,Nat.cast_ofNat]
  have ne : (2:ℚ)*M-2*i ≠ 0 := by linarith
  field_simp [pos.ne',ne]
  ring

theorem formula (le : k ≤ M) (positive : 0 < k) :
    ((2*M).choose M : ℚ)/(2*((2*M-k).choose (M-k) : ℚ)) =
      2^(k-1) * ∏ i ∈ range k, factor M i := by
  rw [show ((2*M).choose M : ℚ)/(2*((2*M-k).choose (M-k) : ℚ)) =
      (((2*M).choose M : ℚ)/((2*M-k).choose (M-k) : ℚ))/2 by ring]
  rw [product_ratio le]
  have eq := prod_congr (s₁ := range k) (s₂ := range k) rfl
    (fun i (h : i ∈ range k) => one_factor ((mem_range.mp h).trans_le le))
  rw [eq,prod_mul_distrib]
  simp only [prod_const,card_range]
  rw [show (2:ℚ)^k=2^(k-1)*2 by rw [←pow_succ]; congr 1; omega]
  ring

theorem erdos_product (le : k ≤ M) (positive : 0 < k) :
    2^(k-1) * ∏ i ∈ range k, factor M i ≤ (extremal (2*M) k : ℚ) := by
  rw [←formula le positive]
  have pos : 0 < (2*M-k).choose (M-k) := Nat.choose_pos (by omega)
  apply (div_le_iff₀ (mul_pos (by decide : (0:ℚ)<2) (by exact_mod_cast pos))).2
  have h := middle_bound le
  exact_mod_cast (h.trans_eq (by ring))

end MathPapers.Combinatorics.HMTMiddleProduct
