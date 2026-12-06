import MathPapers.Combinatorics.DistinctSums

/-! Coefficient orientation, sharpness, and hypotheses of Proposition 4.2. -/

open scoped BigOperators
open MvPolynomial
open MathPapers.Combinatorics.AlonRestricted
open MathPapers.Combinatorics.AlonVandermonde
open MathPapers.Combinatorics.AlonDistinct

namespace MathPapers.Examples.Distinct

/-- Three variables exercise the full alternating determinant. -/
theorem three_variable_coefficient :
    coeff (exponent ![1, 2, 3])
      ((linearSum : MvPolynomial (Fin 3) ℚ) ^ 3 * vandermondePolynomial 3 ℚ) = 1 := by
  have h := vandermonde_coeff_formula (R := ℚ) ![1, 2, 3] 3 (by decide) (by decide)
  rw [← Matrix.det_vandermonde] at h
  norm_num [Fin.prod_univ_succ, Matrix.det_fin_three, Matrix.vandermonde,
    Matrix.cons_val, Nat.factorial] at h
  have hlast : (![1, 2, 3] : Fin 3 → ℕ) 2 = 3 := rfl
  norm_num [hlast] at h
  exact h

/-- Reversing the exponent order reverses the sign: no sorted-size assumption is hidden. -/
theorem reversed_coefficient_sign :
    coeff (exponent ![2, 1])
      ((linearSum : MvPolynomial (Fin 2) ℚ) ^ 2 * vandermondePolynomial 2 ℚ) = -1 := by
  have h := vandermonde_coeff_formula (R := ℚ) ![2, 1] 2 (by decide) (by decide)
  rw [← Matrix.det_vandermonde] at h
  norm_num [Fin.prod_univ_succ, Matrix.det_fin_two, Matrix.vandermonde] at h
  exact h

/-- A zero exponent exercises the vanishing terms in the multinomial extraction. -/
theorem zero_exponent_coefficient :
    coeff (exponent ![0, 2])
      ((linearSum : MvPolynomial (Fin 2) ℚ) ^ 1 * vandermondePolynomial 2 ℚ) = 1 := by
  have h := vandermonde_coeff_formula (R := ℚ) ![0, 2] 1 (by decide) (by decide)
  rw [← Matrix.det_vandermonde] at h
  norm_num [Fin.prod_univ_succ, Matrix.det_fin_two, Matrix.vandermonde] at h
  simpa only [pow_one] using h

/-- The single-set case includes the smallest prime. -/
theorem single_set_mod_two :
    2 ≤ (distinctSums (fun _ : Fin 1 => (Finset.univ : Finset (ZMod 2)))).card := by
  have h := proposition_4_2 (by decide : Nat.Prime 2)
    (fun _ : Fin 1 => (Finset.univ : Finset (ZMod 2)))
    (by decide) (by decide) (by decide)
  exact h

/-- Apply the general proposition to sets of sizes two and three modulo five. -/
theorem two_sets_mod_five :
    3 ≤ (distinctSums ![({0, 1} : Finset (ZMod 5)), {0, 1, 2}]).card := by
  have h := proposition_4_2 (by decide : Nat.Prime 5)
    ![({0, 1} : Finset (ZMod 5)), {0, 1, 2}] (by decide) (by decide) (by decide)
  exact h

/-- The preceding lower bound is attained; only distinct selections count. -/
theorem two_sets_sharp :
    distinctSums ![({0, 1} : Finset (ZMod 5)), {0, 1, 2}] = {1, 2, 3} := by
  ext z
  rw [mem_distinctSums]
  revert z
  decide

/-- The allowed total-size boundary `m = p - 1` is included. -/
theorem characteristic_boundary_mod_three :
    3 ≤ (distinctSums ![(Finset.univ : Finset (ZMod 3)), {0, 1}]).card := by
  have h := proposition_4_2 (by decide : Nat.Prime 3)
    ![(Finset.univ : Finset (ZMod 3)), {0, 1}] (by decide) (by decide) (by decide)
  exact h

/-- Equal set sizes invalidate the proposed bound even when the other hypotheses hold. -/
theorem equal_sizes_counterexample :
    ¬ 2 ≤ (distinctSums (fun _ : Fin 2 => ({0, 1} : Finset (ZMod 5)))).card := by
  have hs : distinctSums (fun _ : Fin 2 => ({0, 1} : Finset (ZMod 5))) = {1} := by
    ext z
    rw [mem_distinctSums]
    revert z
    decide
  rw [hs]
  decide

/-- With sizes five and three modulo five, dropping the size ceiling demands six residues. -/
theorem total_size_counterexample :
    ¬ 6 ≤ (distinctSums ![(Finset.univ : Finset (ZMod 5)), {0, 1, 2}]).card := by
  have h := Finset.card_le_univ (distinctSums
    ![(Finset.univ : Finset (ZMod 5)), {0, 1, 2}])
  simp only [ZMod.card] at h
  omega

end MathPapers.Examples.Distinct
