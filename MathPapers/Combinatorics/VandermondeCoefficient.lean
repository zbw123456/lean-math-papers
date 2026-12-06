import MathPapers.Combinatorics.RestrictedSums
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The coefficient identity behind Alon's Proposition 4.2

Lemma 4.4, author manuscript p. 7. We prove the factorial-cleared identity
using the multinomial expansion and the determinant of falling factorials.
-/

open scoped BigOperators
open MvPolynomial
open MathPapers.Combinatorics.AlonRestricted

namespace MathPapers.Combinatorics.AlonVandermonde

/-- Encode a finite vector of exponents as a monomial index. -/
noncomputable def exponent {σ : Type*} [Fintype σ] (c : σ → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm c

theorem exponent_apply {σ : Type*} [Fintype σ] (c : σ → ℕ) (i : σ) :
    exponent c i = c i := by simp [exponent]

theorem exponent_degree {σ : Type*} [Fintype σ] (c : σ → ℕ) :
    (exponent c).degree = ∑ i, c i := by
  classical
  change (exponent c).sum (fun _ e => e) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [exponent_apply]

theorem prod_X_pow_eq {σ R : Type*} [Fintype σ] [CommRing R] (c : σ → ℕ) :
    (∏ i, X i ^ c i : MvPolynomial σ R) = monomial (exponent c) 1 := by
  classical
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp [exponent_apply]

/-- Extract a coefficient from the multinomial theorem. -/
theorem linearSum_pow_coeff {σ R : Type*} [Fintype σ] [CommRing R]
    (c : σ → ℕ) (m : ℕ) (hc : ∑ i, c i = m) :
    coeff (exponent c) ((linearSum : MvPolynomial σ R) ^ m) =
      (Nat.multinomial Finset.univ c : R) := by
  classical
  rw [linearSum, Finset.sum_pow_eq_sum_piAntidiag, coeff_sum]
  have hmem : c ∈ Finset.piAntidiag Finset.univ m := by
    simp [Finset.mem_piAntidiag, hc]
  rw [Finset.sum_eq_single c]
  · rw [prod_X_pow_eq, ← map_natCast C, coeff_C_mul]
    simp
  · intro b hb hbc
    rw [prod_X_pow_eq, ← map_natCast C, coeff_C_mul, coeff_monomial]
    have hne : exponent b ≠ exponent c := by
      intro he
      apply hbc
      funext i
      simpa [exponent_apply] using congrArg (fun t : σ →₀ ℕ => t i) he
    simp [hne]
  · exact fun h => (h hmem).elim

/-- Factorial-weighted coefficient extraction turns a monomial into falling factorials. -/
theorem scaled_monomial_coeff {σ R : Type*} [Fintype σ] [CommRing R]
    (c b : σ → ℕ) (m : ℕ) (hsum : ∑ i, c i = m + ∑ i, b i) :
    (∏ i, ((c i).factorial : R)) *
      coeff (exponent c) ((linearSum : MvPolynomial σ R) ^ m * ∏ i, X i ^ b i) =
    (m.factorial : R) * ∏ i, ((c i).descFactorial (b i) : R) := by
  classical
  rw [prod_X_pow_eq, coeff_mul_monomial']
  by_cases hb : ∀ i, b i ≤ c i
  · have hbc : exponent b ≤ exponent c := by
      intro i
      simpa only [exponent_apply] using hb i
    rw [if_pos hbc, mul_one]
    have hsub : exponent c - exponent b = exponent (fun i => c i - b i) := by
      ext i
      simp [exponent_apply]
    have hdiff : ∑ i, (c i - b i) = m := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hb i), hsum, Nat.add_sub_cancel]
    rw [hsub, linearSum_pow_coeff _ _ hdiff]
    have hfac : (∏ i, (c i).factorial) =
        (∏ i, (c i - b i).factorial) * ∏ i, (c i).descFactorial (b i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => (Nat.factorial_mul_descFactorial (hb i)).symm)
    have hn : (∏ i, (c i).factorial) * Nat.multinomial Finset.univ (fun i => c i - b i) =
        m.factorial * ∏ i, (c i).descFactorial (b i) := by
      rw [hfac, Nat.mul_right_comm, Nat.multinomial_spec, hdiff]
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun k : ℕ => (k : R)) hn
  · have hbc : ¬ exponent b ≤ exponent c := by
      intro he
      apply hb
      intro i
      simpa only [exponent_apply] using he i
    rw [if_neg hbc, mul_zero]
    obtain ⟨i, hi⟩ := not_forall.mp hb
    have hz : (c i).descFactorial (b i) = 0 := Nat.descFactorial_of_lt (Nat.lt_of_not_ge hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]), mul_zero]

theorem sum_fin_val (n : ℕ) : (∑ i : Fin n, (i : ℕ)) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih, Nat.choose_succ_succ,
      Nat.choose_one_right]
    change n.choose 2 + n = n + n.choose 2
    omega

/-- Orientation agrees with the paper: the later variable minus the earlier one. -/
noncomputable def vandermondePolynomial (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R := (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin n) R))).det

theorem vandermondePolynomial_eq_prod (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePolynomial n R = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) :=
  Matrix.det_vandermonde _

/-- Expanding the determinant by columns aligns each variable with its exponent. -/
theorem vandermondePolynomial_expansion (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePolynomial n R = ∑ s : Equiv.Perm (Fin n),
      C ((s.sign : ℤ) : R) * ∏ i : Fin n, X i ^ (s i).val := by
  rw [vandermondePolynomial, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, map_intCast]

/-- The determinant of the monic falling-factorial basis is the Vandermonde determinant. -/
theorem falling_factorial_det {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (c : Fin n → ℕ) :
    (Matrix.of (fun i j : Fin n => ((c i).descFactorial j.val : R))).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((c j : R) - (c i : R)) := by
  rw [← Matrix.det_vandermonde]
  symm
  convert Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => (c i : R)) (fun j : Fin n => descPochhammer R j.val)
    (fun j => descPochhammer_natDegree R j.val)
    (fun j => monic_descPochhammer R j.val) using 1
  simp only [descPochhammer_eval_eq_descFactorial]

/-- Alon, Lemma 4.4 with denominators cleared; valid in every integral domain. -/
theorem vandermonde_coeff_identity {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (c : Fin n → ℕ) (m : ℕ) (hsum : ∑ i, c i = m + n.choose 2) :
    (∏ i, ((c i).factorial : R)) * coeff (exponent c)
      ((linearSum : MvPolynomial (Fin n) R) ^ m * vandermondePolynomial n R) =
    (m.factorial : R) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((c j : R) - (c i : R)) := by
  classical
  rw [vandermondePolynomial_expansion, Finset.mul_sum, coeff_sum, Finset.mul_sum,
    ← falling_factorial_det c, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [mul_left_comm ((linearSum : MvPolynomial (Fin n) R) ^ m), coeff_C_mul]
  have hs : ∑ i : Fin n, ((s i).val : ℕ) = n.choose 2 := by
    rw [Equiv.sum_comp s, sum_fin_val]
  rw [mul_left_comm (∏ i, ((c i).factorial : R)),
    scaled_monomial_coeff c (fun i => (s i).val) m (by rw [hs]; exact hsum)]
  ring

/-- The Vandermonde polynomial has total degree at most the number of pairs. -/
theorem vandermondePolynomial_totalDegree_le (n : ℕ) (R : Type*) [CommRing R] :
    (vandermondePolynomial n R).totalDegree ≤ n.choose 2 := by
  classical
  rw [vandermondePolynomial_expansion]
  apply totalDegree_finsetSum_le
  intro s _
  rw [prod_X_pow_eq]
  calc
    _ ≤ (C ((s.sign : ℤ) : R) : MvPolynomial (Fin n) R).totalDegree +
        (monomial (exponent (fun i => (s i).val)) (1 : R)).totalDegree := totalDegree_mul _ _
    _ ≤ (exponent (fun i => (s i).val)).degree := by
      rw [totalDegree_C, zero_add]
      exact totalDegree_monomial_le _ _
    _ = n.choose 2 := by rw [exponent_degree, Equiv.sum_comp s, sum_fin_val]

/-- The restriction is precisely pairwise distinctness of the coordinates. -/
theorem vandermondePolynomial_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (v : Fin n → R) :
    eval v (vandermondePolynomial n R) ≠ 0 ↔ Function.Injective v := by
  rw [vandermondePolynomial_eq_prod]
  simp only [eval_prod, eval_sub, eval_X]
  rw [← Matrix.det_vandermonde]
  exact Matrix.det_vandermonde_ne_zero_iff

/-- The quotient form of Lemma 4.4, with the necessary nonzero denominators explicit. -/
theorem vandermonde_coeff_formula {R : Type*} [Field R] {n : ℕ}
    (c : Fin n → ℕ) (m : ℕ) (hsum : ∑ i, c i = m + n.choose 2)
    (hfac : ∀ i, ((c i).factorial : R) ≠ 0) :
    coeff (exponent c)
      ((linearSum : MvPolynomial (Fin n) R) ^ m * vandermondePolynomial n R) =
    (m.factorial : R) / (∏ i, ((c i).factorial : R)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((c j : R) - (c i : R)) := by
  classical
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => hfac i))).mpr
  simpa only [mul_comm] using vandermonde_coeff_identity (R := R) c m hsum

end MathPapers.Combinatorics.AlonVandermonde
