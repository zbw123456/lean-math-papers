import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite weighted Bhatia–Davis inequality

Source: Bhatia and Davis (2000), DOI 10.1080/00029890.2000.12005203.
The scalar formula and elementary gap proof are cross-checked against
V. N. Murty (2003), Crux Mathematicorum 29(5), pp. 309–310, equations (2)–(5).

Scope: finite, nonnegative real weights summing to one. This is not a
formalization of the operator-valued results in the 2000 paper.
The proof is developed here from elementary finite sums, without importing
an existing variance bound. See papers/bhatia-davis-2000.md for the mapping.
-/

open scoped BigOperators

namespace MathPapers.Probability

variable {ι : Type*}

/-- The mean of a finite weighted family. -/
noncomputable def mean (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * x i

/-- Population variance; weights are normalized in the theorem hypotheses. -/
noncomputable def variance (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (x i - mean s w x) ^ 2

theorem variance_nonneg (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ variance s w x := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- Expanding the centered second moment. -/
theorem variance_eq_second_moment_sub_mean_sq (s : Finset ι) (w x : ι → ℝ)
    (hsum : ∑ i ∈ s, w i = 1) :
    variance s w x = (∑ i ∈ s, w i * x i ^ 2) - (mean s w x) ^ 2 := by
  unfold variance
  calc
    (∑ i ∈ s, w i * (x i - mean s w x) ^ 2) =
        (∑ i ∈ s, w i * x i ^ 2) -
          2 * mean s w x * (∑ i ∈ s, w i * x i) +
          (mean s w x) ^ 2 * (∑ i ∈ s, w i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hsum]; change _ - 2 * mean s w x * mean s w x + _ * 1 = _; ring

/-- The exact nonnegative gap behind the variance bound. -/
theorem bhatia_davis_gap (s : Finset ι) (w x : ι → ℝ) (m M : ℝ)
    (hsum : ∑ i ∈ s, w i = 1) :
    (M - mean s w x) * (mean s w x - m) - variance s w x =
      ∑ i ∈ s, w i * (M - x i) * (x i - m) := by
  rw [variance_eq_second_moment_sub_mean_sq s w x hsum]
  have hexpand : (∑ i ∈ s, w i * (M - x i) * (x i - m)) =
      (M + m) * (∑ i ∈ s, w i * x i) -
        (∑ i ∈ s, w i * x i ^ 2) - M * m * (∑ i ∈ s, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hexpand, hsum]
  change (M - mean s w x) * (mean s w x - m) - _ =
    (M + m) * mean s w x - _ - M * m * 1
  ring

/-- Bhatia–Davis for any finite probability distribution in `[m, M]`. -/
theorem bhatia_davis (s : Finset ι) (w x : ι → ℝ) (m M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ M) :
    variance s w x ≤ (M - mean s w x) * (mean s w x - m) := by
  have hgap := bhatia_davis_gap s w x m M hsum
  have hnonneg : 0 ≤ ∑ i ∈ s, w i * (M - x i) * (x i - m) :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr (hx i hi).2))
        (sub_nonneg.mpr (hx i hi).1)
  linarith

/-- Equality allows arbitrary values at zero-weight indices. -/
theorem bhatia_davis_eq_iff (s : Finset ι) (w x : ι → ℝ) (m M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ M) :
    variance s w x = (M - mean s w x) * (mean s w x - m) ↔
      ∀ i ∈ s, w i = 0 ∨ x i = m ∨ x i = M := by
  have hnonneg : ∀ i ∈ s, 0 ≤ w i * (M - x i) * (x i - m) :=
    fun i hi => mul_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr (hx i hi).2))
      (sub_nonneg.mpr (hx i hi).1)
  have hgap := bhatia_davis_gap s w x m M hsum
  constructor
  · intro h
    have hz : (∑ i ∈ s, w i * (M - x i) * (x i - m)) = 0 := by linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz
    intro i hi
    rcases mul_eq_zero.mp (heach i hi) with hleft | hright
    · rcases mul_eq_zero.mp hleft with hw0 | hM
      · exact Or.inl hw0
      · exact Or.inr (Or.inr (sub_eq_zero.mp hM).symm)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hright))
  · intro h
    have hz : (∑ i ∈ s, w i * (M - x i) * (x i - m)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases h i hi with hw0 | hm | hM
      · simp [hw0]
      · simp [hm]
      · simp [hM]
    linarith

/-- The mean-sensitive bound is at most the classical range bound. -/
theorem mean_bound_le_range_bound (m M μ : ℝ) :
    (M - μ) * (μ - m) ≤ (M - m) ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * μ - m - M)]

/-- Popoviciu's bound as a corollary; its original date is 1935. -/
theorem variance_le_range_sq (s : Finset ι) (w x : ι → ℝ) (m M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ M) :
    variance s w x ≤ (M - m) ^ 2 / 4 :=
  (bhatia_davis s w x m M hw hsum hx).trans (mean_bound_le_range_bound m M _)

/-- The equally weighted finite-sample formula in Murty (2003), equation (2). -/
theorem uniform_bhatia_davis (s : Finset ι) (x : ι → ℝ) (m M : ℝ)
    (hs : s.Nonempty) (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ M) :
    (∑ i ∈ s, (x i - (∑ j ∈ s, x j) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) ≤
      (M - (∑ i ∈ s, x i) / (s.card : ℝ)) *
        ((∑ i ∈ s, x i) / (s.card : ℝ) - m) := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  have hsum : (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    simp [mul_inv_cancel₀ hc]
  have hmean : mean s (fun _ => (s.card : ℝ)⁻¹) x =
      (∑ i ∈ s, x i) / (s.card : ℝ) := by
    unfold mean
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  have h := bhatia_davis s (fun _ => (s.card : ℝ)⁻¹) x m M
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hsum hx
  simpa only [variance, hmean, ← Finset.mul_sum, ← Finset.sum_mul,
    div_eq_mul_inv, mul_comm] using h

end MathPapers.Probability
