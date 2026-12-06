import MathPapers.Combinatorics.VandermondeCoefficient
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Alon's Proposition 4.7: sums with `a * b ≠ 1`

Use `h = X₀ X₁ - 1` in the local Theorem 4.1. The coefficient is a
binomial coefficient; saturation is reduced to total size `p + 3`.
The one-element sides are handled separately, without a negative exponent.
-/

open scoped BigOperators
open MvPolynomial
open MathPapers.Combinatorics.AlonRestricted
open MathPapers.Combinatorics.AlonVandermonde

namespace MathPapers.Combinatorics.AlonProduct

noncomputable def productRestriction {R : Type*} [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 * X 1 - 1

noncomputable def productRestrictedSums {R : Type*} [CommRing R] (A B : Finset R) : Finset R :=
  restrictedSums ![A, B] productRestriction

theorem productRestriction_eval {R : Type*} [CommRing R] (v : Fin 2 → R) :
    eval v productRestriction = v 0 * v 1 - 1 := by
  simp [productRestriction]

theorem mem_productRestrictedSums {R : Type*} [CommRing R] (A B : Finset R) (z : R) :
    z ∈ productRestrictedSums A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b ≠ 1 ∧ a + b = z := by
  rw [productRestrictedSums, mem_restrictedSums]
  constructor
  · rintro ⟨v, hv, hh, hz⟩
    refine ⟨v 0, hv 0, v 1, hv 1, ?_, ?_⟩
    · simpa only [productRestriction_eval, sub_ne_zero] using hh
    · simpa only [Fin.sum_univ_two] using hz
  · rintro ⟨a, ha, b, hb, hab, hz⟩
    refine ⟨![a, b], ?_, ?_, ?_⟩
    · simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro ha hb
    · simpa only [productRestriction_eval, Matrix.cons_val_zero, Matrix.cons_val_one, sub_ne_zero] using hab
    · simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hz

theorem productRestrictedSums_mono {R : Type*} [CommRing R]
    {A B C D : Finset R} (hAC : A ⊆ C) (hBD : B ⊆ D) :
    productRestrictedSums A B ⊆ productRestrictedSums C D := by
  intro z hz
  obtain ⟨a, ha, b, hb, hab, hz⟩ := (mem_productRestrictedSums A B z).mp hz
  exact (mem_productRestrictedSums C D z).mpr ⟨a, hAC ha, b, hBD hb, hab, hz⟩

theorem productRestrictedSums_comm {R : Type*} [CommRing R] (A B : Finset R) :
    productRestrictedSums A B = productRestrictedSums B A := by
  ext z
  rw [mem_productRestrictedSums, mem_productRestrictedSums]
  constructor <;> rintro ⟨a, ha, b, hb, hab, hz⟩
  · exact ⟨b, hb, a, ha, by simpa only [mul_comm] using hab, by simpa only [add_comm] using hz⟩
  · exact ⟨b, hb, a, ha, by simpa only [mul_comm] using hab, by simpa only [add_comm] using hz⟩

theorem productRestrictedSums_empty_left {R : Type*} [CommRing R] (B : Finset R) :
    productRestrictedSums ∅ B = ∅ := by
  classical
  ext z
  simp [mem_productRestrictedSums]

theorem productRestrictedSums_zero_left {R : Type*} [CommRing R] [Nontrivial R]
    (B : Finset R) : productRestrictedSums {0} B = B := by
  classical
  ext z
  simp [mem_productRestrictedSums]

theorem linearSum_power_degree_le {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) :
    ((linearSum : MvPolynomial (Fin 2) R) ^ m).totalDegree ≤ m := by
  calc
    _ ≤ m * (linearSum : MvPolynomial (Fin 2) R).totalDegree := totalDegree_pow _ _
    _ ≤ m * 1 := Nat.mul_le_mul_left m linearSum_totalDegree_le
    _ = m := Nat.mul_one m

/-- The constant term of `h` cannot contribute in degree `u+v+2`.
Multiplication by `X₀X₁` shifts the coefficient to the binary multinomial. -/
theorem productRestriction_coeff {R : Type*} [CommRing R] [Nontrivial R] (u v : ℕ) :
    coeff (exponent ![u + 1, v + 1])
      ((linearSum : MvPolynomial (Fin 2) R) ^ (u + v) * productRestriction) =
      ((u + v).choose u : R) := by
  have hlow : coeff (exponent ![u + 1, v + 1])
      ((linearSum : MvPolynomial (Fin 2) R) ^ (u + v)) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change ((linearSum : MvPolynomial (Fin 2) R) ^ (u + v)).totalDegree <
      (exponent ![u + 1, v + 1]).degree
    rw [exponent_degree]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdeg := linearSum_power_degree_le (R := R) (u + v)
    omega
  have he : exponent ![u + 1, v + 1] =
      exponent ![u, v] + Finsupp.single 0 1 + Finsupp.single 1 1 := by
    apply Finsupp.ext
    simp [Fin.forall_fin_two, exponent_apply]
  rw [productRestriction, mul_sub, mul_one, coeff_sub, hlow, sub_zero,
    ← mul_assoc, he, coeff_mul_X, coeff_mul_X]
  rw [linearSum_pow_coeff ![u, v] (u + v) (by simp [Fin.sum_univ_two])]
  have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hfin, Nat.binomial_eq_choose (by decide : (0 : Fin 2) ≠ 1)]
  rfl

theorem productRestriction_totalDegree {R : Type*} [CommRing R] [Nontrivial R] :
    (productRestriction : MvPolynomial (Fin 2) R).totalDegree = 2 := by
  have hu : (productRestriction : MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
    calc
      _ ≤ (X 0 * X 1 : MvPolynomial (Fin 2) R).totalDegree := by
        simpa only [productRestriction, map_one] using
          totalDegree_sub_C_le (X 0 * X 1 : MvPolynomial (Fin 2) R) (1 : R)
      _ ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree +
          (X (1 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree := totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  have hc : coeff (exponent ![1, 1]) (productRestriction : MvPolynomial (Fin 2) R) = 1 := by
    simpa using productRestriction_coeff (R := R) 0 0
  have hl := le_totalDegree (mem_support_iff.mpr (show
      coeff (exponent ![1, 1]) (productRestriction : MvPolynomial (Fin 2) R) ≠ 0 by
    rw [hc]; exact one_ne_zero))
  change (exponent ![1, 1]).degree ≤ (productRestriction : MvPolynomial (Fin 2) R).totalDegree at hl
  rw [exponent_degree] at hl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
  omega

/-- A binomial coefficient of order less than the prime cannot vanish modulo it. -/
theorem binomial_ne_zero {p u v : ℕ} (hp : p.Prime) (hm : u + v < p) :
    ((u + v).choose u : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ (u + v).choose u := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hfac : (u + v).choose u ∣ (u + v).factorial := by
    refine ⟨u.factorial * v.factorial, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u v)
    simpa only [Nat.add_sub_cancel_left, Nat.mul_assoc] using h.symm
  exact (Nat.not_le_of_lt hm) (hp.dvd_factorial.mp (hd.trans hfac))

theorem productRestriction_coeff_ne_zero {p u v : ℕ} (hp : p.Prime) (hm : u + v < p) :
    coeff (exponent ![u + 1, v + 1])
      ((linearSum : MvPolynomial (Fin 2) (ZMod p)) ^ (u + v) * productRestriction) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [productRestriction_coeff]
  exact binomial_ne_zero hp hm

/-- The polynomial core: write the two sizes as `u+2` and `v+2`. -/
theorem polynomial_bound {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (u v : ℕ) (hA : A.card = u + 2) (hB : B.card = v + 2) (hm : u + v < p) :
    u + v + 1 ≤ (productRestrictedSums A B).card := by
  letI : Fact p.Prime := ⟨hp⟩
  have hdegree : (exponent ![u + 1, v + 1]).degree = u + v + 2 := by
    rw [exponent_degree]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hsize : ∀ i : Fin 2, (![A, B] i).card = exponent ![u + 1, v + 1] i + 1 := by
    simp [Fin.forall_fin_two, exponent_apply, hA, hB, Nat.add_assoc]
  have h := (theorem_4_1 hp ![A, B] productRestriction (exponent ![u + 1, v + 1])
    hsize (by rw [productRestriction_totalDegree, hdegree]; omega)
    (by rw [productRestriction_totalDegree, hdegree, Nat.add_sub_cancel]
        exact productRestriction_coeff_ne_zero hp hm)).1
  simpa only [productRestriction_totalDegree, hdegree, Nat.add_sub_cancel] using h

theorem bound_of_small_cards {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hsum : A.card + B.card ≤ p + 3) :
    A.card + B.card - 3 ≤ (productRestrictedSums A B).card := by
  have h := polynomial_bound hp A B (A.card - 2) (B.card - 2) (by omega) (by omega) (by omega)
  omega

/-- Fixing a left element excludes at most its inverse from the right set.
The proof also covers the fixed element zero. -/
theorem right_card_sub_one_le {R : Type*} [Field R] (A B : Finset R) (hA : A.Nonempty) :
    B.card - 1 ≤ (productRestrictedSums A B).card := by
  classical
  obtain ⟨a, ha⟩ := hA
  have hsub : (B.erase a⁻¹).image (fun b => a + b) ⊆ productRestrictedSums A B := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hbne, hb⟩ := Finset.mem_erase.mp hb
    apply (mem_productRestrictedSums A B _).mpr
    refine ⟨a, ha, b, hb, ?_, rfl⟩
    intro hab
    have ha0 := left_ne_zero_of_mul_eq_one hab
    exact hbne (mul_left_cancel₀ ha0 (by rw [hab, mul_inv_cancel₀ ha0]))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_right_injective a)] at hc
  exact Finset.pred_card_le_card_erase.trans hc

/-- Singleton sides do not meet the exponent hypotheses of the polynomial core. -/
theorem bound_of_small_side {R : Type*} [Field R] (A B : Finset R)
    (hA : A.Nonempty) (hB : B.Nonempty) (hsmall : A.card ≤ 1 ∨ B.card ≤ 1) :
    A.card + B.card - 3 ≤ (productRestrictedSums A B).card := by
  rcases hsmall with hleft | hright
  · have h := right_card_sub_one_le A B hA
    omega
  · have h := right_card_sub_one_le B A hB
    rw [productRestrictedSums_comm B A] at h
    omega

/-- Keep the left set and shrink the right to total size exactly `p+3`.
The saturation hypothesis itself forces both selected sides to have size at least two. -/
theorem exists_saturating_right_subset {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hsize : p ≤ A.card + B.card - 3) :
    ∃ D ⊆ B, D.card = p + 3 - A.card ∧ 2 ≤ A.card ∧ 2 ≤ D.card ∧
      A.card + D.card = p + 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hAc : A.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ A
  have hBc : B.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ B
  have hp0 := hp.pos
  have hsub : p + 3 - A.card ≤ B.card := by omega
  obtain ⟨D, hDB, hD⟩ := Finset.exists_subset_card_eq hsub
  refine ⟨D, hDB, hD, ?_, ?_, ?_⟩ <;> omega

theorem saturated_eq_univ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p))
    (hsize : p ≤ A.card + B.card - 3) : productRestrictedSums A B = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨D, hDB, _, hAtwo, hDtwo, hsum⟩ := exists_saturating_right_subset hp A B hsize
  have hbound := bound_of_small_cards hp A D hAtwo hDtwo (by omega)
  have hmono := Finset.card_le_card (productRestrictedSums_mono (Finset.Subset.refl A) hDB)
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ, ZMod.card]
  omega

/-- Natural-number lower bound for the two nonempty input sets. -/
theorem product_restricted_sum_bound {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 3) ≤ (productRestrictedSums A B).card := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hsmall : A.card ≤ 1 ∨ B.card ≤ 1
  · exact (Nat.min_le_right _ _).trans (bound_of_small_side A B hA hB hsmall)
  · have hAtwo : 2 ≤ A.card := by omega
    have hBtwo : 2 ≤ B.card := by omega
    by_cases hsum : A.card + B.card ≤ p + 3
    · exact (Nat.min_le_right _ _).trans (bound_of_small_cards hp A B hAtwo hBtwo hsum)
    · rw [saturated_eq_univ A B (by omega), Finset.card_univ, ZMod.card]
      exact Nat.min_le_left _ _

/-- Alon (1999), Proposition 4.7, author manuscript p. 8.
The subtraction is in `ℤ`, as in the paper, including the two-singleton case. -/
theorem proposition_4_7 {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min (p : ℤ) ((A.card : ℤ) + (B.card : ℤ) - 3) ≤
      ((productRestrictedSums A B).card : ℤ) := by
  have h := product_restricted_sum_bound hp A B hA hB
  omega

end MathPapers.Combinatorics.AlonProduct
