import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Alon's polynomial proof of Cauchy–Davenport

Reconstruction of Theorem 3.2 in Alon (1999), author manuscript pp. 4–5.
The only major theorem reused is the Combinatorial Nullstellensatz.
This file does not import a Cauchy–Davenport or other sumset-bound module.
-/

open scoped BigOperators Pointwise
open MvPolynomial

namespace MathPapers.Combinatorics.Alon

/-- Exponent of the monomial `X_false ^ a * X_true ^ b`. -/
noncomputable def exponent (a b : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false a + Finsupp.single true b

theorem exponent_degree (a b : ℕ) : (exponent a b).degree = a + b := by
  simp [exponent, Finsupp.degree_add, Finsupp.degree_single]

/-- The polynomial vanishing whenever the sum of its inputs belongs to `S`. -/
noncomputable def sumPolynomial {R : Type*} [CommRing R] (S : Finset R) :
    MvPolynomial Bool R :=
  ∏ c ∈ S, (X false + X true - C c)

theorem sumPolynomial_totalDegree_le {R : Type*} [CommRing R] [Nontrivial R]
    (S : Finset R) : (sumPolynomial S).totalDegree ≤ S.card := by
  unfold sumPolynomial
  calc
    _ ≤ ∑ c ∈ S, (X false + X true - C c : MvPolynomial Bool R).totalDegree :=
      totalDegree_finset_prod _ _
    _ ≤ ∑ _c ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro c hc
      exact (totalDegree_sub_C_le _ _).trans
        ((totalDegree_add _ _).trans (by simp [totalDegree_X]))
    _ = S.card := by simp

theorem sumPolynomial_coeff_above {R : Type*} [CommRing R] [Nontrivial R]
    (S : Finset R) (a b : ℕ) (h : S.card < a + b) :
    coeff (exponent a b) (sumPolynomial S) = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  change (sumPolynomial S).totalDegree < (exponent a b).degree
  rw [exponent_degree]
  exact (sumPolynomial_totalDegree_le S).trans_lt h

theorem exponent_sub_false (a b : ℕ) :
    exponent (a + 1) b - Finsupp.single false 1 = exponent a b := by
  ext i
  cases i <;> simp [exponent]

theorem exponent_sub_true (a b : ℕ) :
    exponent a (b + 1) - Finsupp.single true 1 = exponent a b := by
  ext i
  cases i <;> simp [exponent]

/-- Top-degree coefficients of the product obey Pascal's recursion. -/
theorem sumPolynomial_top_coeff {R : Type*} [CommRing R] [Nontrivial R]
    (S : Finset R) (a b : ℕ) (h : a + b = S.card) :
    coeff (exponent a b) (sumPolynomial S) = (Nat.choose (a + b) a : R) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    simp only [Finset.card_empty] at h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, sumPolynomial, exponent]
  | @insert c S hc ih =>
    have hab : a + b = S.card + 1 := by simpa [Finset.card_insert_of_not_mem hc] using h
    have hzero := sumPolynomial_coeff_above S a b (by omega)
    have hprod : sumPolynomial (insert c S) =
        (X false + X true - C c) * sumPolynomial S := by
      simp [sumPolynomial, hc]
    rw [hprod, sub_mul, add_mul, coeff_sub, coeff_add, coeff_C_mul, hzero,
      mul_zero, sub_zero, coeff_X_mul', coeff_X_mul']
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        have hf : false ∉ (exponent 0 (b + 1)).support := by simp [exponent]
        have ht : true ∈ (exponent 0 (b + 1)).support := by simp [exponent]
        rw [if_neg hf, if_pos ht, zero_add, exponent_sub_true, ih 0 b (by omega)]
        simp
    | succ a =>
      cases b with
      | zero =>
        have hf : false ∈ (exponent (a + 1) 0).support := by simp [exponent]
        have ht : true ∉ (exponent (a + 1) 0).support := by simp [exponent]
        rw [if_pos hf, if_neg ht, add_zero, exponent_sub_false, ih a 0 (by omega)]
        simp
      | succ b =>
        have hfalse : false ∈ (exponent (a + 1) (b + 1)).support := by simp [exponent]
        have htrue : true ∈ (exponent (a + 1) (b + 1)).support := by simp [exponent]
        rw [if_pos hfalse, if_pos htrue, exponent_sub_false, exponent_sub_true,
          ih a (b + 1) (by omega), ih (a + 1) b (by omega)]
        rw [show a + 1 + b = a + (b + 1) by omega]
        rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega,
          Nat.choose_succ_succ, Nat.cast_add]

/-- A binomial coefficient of total degree below the prime is nonzero modulo that prime. -/
theorem binomial_cast_ne_zero {p a b : ℕ} (hp : p.Prime) (hab : a + b < p) :
    (Nat.choose (a + b) a : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ Nat.choose (a + b) a := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hfac : Nat.choose (a + b) a ∣ (a + b).factorial := by
    refine ⟨a.factorial * b.factorial, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    simpa only [Nat.add_sub_cancel_left, Nat.mul_assoc] using h.symm
  exact (Nat.not_le_of_lt hab) (hp.dvd_factorial.mp (hd.trans hfac))

/-- Every factor corresponds to a forbidden sum, hence the polynomial vanishes on the grid. -/
theorem sumPolynomial_eval_zero {R : Type*} [CommRing R]
    (S : Finset R) (v : Bool → R) (hv : v false + v true ∈ S) :
    eval v (sumPolynomial S) = 0 := by
  classical
  rw [sumPolynomial, eval_prod]
  apply Finset.prod_eq_zero hv
  simp

/-- The dense case is proved by intersecting `A` with the translate `g - B`. -/
theorem dense_sumset_eq_univ {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (hsize : p < A.card + B.card) :
    A + B = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro g
  let D := B.image (fun b => g - b)
  have hD : D.card = B.card := Finset.card_image_of_injective _ sub_right_injective
  have hinter : (A ∩ D).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ A) (Finset.subset_univ D) (by simpa [hD, ZMod.card] using hsize)
  obtain ⟨a, ha⟩ := hinter
  obtain ⟨haA, haD⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hb, hgb⟩ := Finset.mem_image.mp haD
  exact Finset.mem_add.mpr ⟨a, haA, b, hb, (sub_eq_iff_eq_add.mp hgb).symm⟩

/-- Alon (1999), Theorem 3.2, reconstructed through the polynomial method.
No existing sumset lower bound is used in this proof or its helper lemmas. -/
theorem cauchy_davenport_polynomial {p : ℕ} (hp : p.Prime)
    (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hlarge : p < A.card + B.card
  · rw [dense_sumset_eq_univ A B hlarge, Finset.card_univ, ZMod.card]
    exact Nat.min_le_left _ _
  · have hsize : A.card + B.card ≤ p := Nat.le_of_not_gt hlarge
    have hApos : 0 < A.card := Finset.card_pos.mpr hA
    have hBpos : 0 < B.card := Finset.card_pos.mpr hB
    by_contra hbound
    have hsmall : (A + B).card ≤ A.card + B.card - 2 := by
      rw [min_eq_right (show A.card + B.card - 1 ≤ p by omega)] at hbound
      omega
    obtain ⟨D, hsumD, _hDuniv, hDcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (A + B)) hsmall
      (show A.card + B.card - 2 ≤ (Finset.univ : Finset (ZMod p)).card by
        simp only [Finset.card_univ, ZMod.card]
        omega)
    let a := A.card - 1
    let b := B.card - 1
    have hab : a + b = D.card := by dsimp [a, b]; omega
    have habp : a + b < p := by dsimp [a, b]; omega
    have hcoeff : coeff (exponent a b) (sumPolynomial D) ≠ 0 := by
      rw [sumPolynomial_top_coeff D a b hab]
      exact binomial_cast_ne_zero hp habp
    have hdegree : (sumPolynomial D).totalDegree = (exponent a b).degree := by
      apply le_antisymm
      · rw [exponent_degree, hab]
        exact sumPolynomial_totalDegree_le D
      · exact le_totalDegree (mem_support_iff.mpr hcoeff)
    let grid : Bool → Finset (ZMod p) := fun i => if i then B else A
    have hgrid : ∀ i, (exponent a b) i < (grid i).card := by
      intro i
      cases i
      · simpa [exponent, grid, a] using (Nat.sub_lt hApos (by decide : 0 < 1))
      · simpa [exponent, grid, b] using (Nat.sub_lt hBpos (by decide : 0 < 1))
    obtain ⟨v, hv, hnonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
      (sumPolynomial D) (exponent a b) hcoeff hdegree grid hgrid
    apply hnonzero
    apply sumPolynomial_eval_zero D v
    apply hsumD
    exact Finset.mem_add.mpr ⟨v false, hv false, v true, hv true, rfl⟩

end MathPapers.Combinatorics.Alon
