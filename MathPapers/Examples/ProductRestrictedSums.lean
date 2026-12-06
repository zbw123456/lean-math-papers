import MathPapers.Combinatorics.ProductRestrictedSums

/-! Coefficients, small sides, saturation and assumption checks for Proposition 4.7. -/

open MvPolynomial
open MathPapers.Combinatorics.AlonRestricted
open MathPapers.Combinatorics.AlonVandermonde
open MathPapers.Combinatorics.AlonProduct

namespace MathPapers.Examples.ProductRestrictedSums

theorem mixed_coefficient_mod_seven :
    coeff (exponent ![3, 2])
      ((linearSum : MvPolynomial (Fin 2) (ZMod 7)) ^ 3 * productRestriction) = 3 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := productRestriction_coeff (R := ZMod 7) 2 1
  exact h

theorem exponent_zero_coefficient :
    coeff (exponent ![1, 1]) (productRestriction : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using productRestriction_coeff (R := ZMod 2) 0 0

/-- At `m=p`, the binomial coefficient can vanish; the shrinking step is essential. -/
theorem characteristic_coefficient_cancels :
    coeff (exponent ![3, 4])
      ((linearSum : MvPolynomial (Fin 2) (ZMod 5)) ^ 5 * productRestriction) = 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := productRestriction_coeff (R := ZMod 5) 2 3
  simpa using h

theorem zero_multiplier_boundary (B : Finset (ZMod 5)) : productRestrictedSums {0} B = B := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact productRestrictedSums_zero_left B

theorem inverse_singletons :
    productRestrictedSums ({2} : Finset (ZMod 5)) {3} = ∅ := by
  ext z
  rw [mem_productRestrictedSums]
  revert z
  decide

theorem two_singletons_integer_boundary :
    (-1 : ℤ) ≤ ((productRestrictedSums ({2} : Finset (ZMod 5)) {3}).card : ℤ) := by
  have h := proposition_4_7 (by decide : Nat.Prime 5)
    ({2} : Finset (ZMod 5)) {3} (by simp) (by simp)
  exact h

/-- Fixing a singleton excludes only its inverse, even with a large opposite side. -/
theorem singleton_left_large_right :
    4 ≤ (productRestrictedSums ({1} : Finset (ZMod 5)) Finset.univ).card := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := right_card_sub_one_le ({1} : Finset (ZMod 5)) Finset.univ (by simp)
  exact h

theorem singleton_right_large_left :
    3 ≤ (productRestrictedSums (Finset.univ : Finset (ZMod 5)) {1}).card := by
  have h := product_restricted_sum_bound (by decide : Nat.Prime 5)
    (Finset.univ : Finset (ZMod 5)) {1} (by simp) (by simp)
  exact h

/-- The polynomial argument includes its smallest degree and the prime two. -/
theorem prime_two_polynomial_boundary :
    1 ≤ (productRestrictedSums (Finset.univ : Finset (ZMod 2)) Finset.univ).card := by
  exact polynomial_bound (by decide : Nat.Prime 2) _ _ 0 0 (by decide) (by decide) (by decide)

theorem positive_exponent_bound :
    3 ≤ (productRestrictedSums ({0, 1, 6} : Finset (ZMod 7)) {0, 1, 6}).card := by
  have h := bound_of_small_cards (by decide : Nat.Prime 7)
    ({0, 1, 6} : Finset (ZMod 7)) {0, 1, 6} (by decide) (by decide) (by decide)
  exact h

theorem positive_exponent_sharp :
    productRestrictedSums ({0, 1, 6} : Finset (ZMod 7)) {0, 1, 6} = {0, 1, 6} := by
  ext z
  rw [mem_productRestrictedSums]
  revert z
  decide

theorem unequal_sizes_sharp :
    productRestrictedSums ({1, 3} : Finset (ZMod 7)) {1, 3, 5} = {4, 6} := by
  ext z
  rw [mem_productRestrictedSums]
  revert z
  decide

theorem critical_saturation :
    productRestrictedSums ({0, 1, 2, 3} : Finset (ZMod 5)) {0, 1, 2, 3} = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ _ _ (by decide)

theorem strict_saturation :
    productRestrictedSums (Finset.univ : Finset (ZMod 5)) Finset.univ = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ _ _ (by decide)

/-- Full five-element sets shrink on the right to exactly three elements. -/
theorem proper_saturating_subset :
    ∃ D ⊂ (Finset.univ : Finset (ZMod 5)), D.card = 3 := by
  obtain ⟨D, hDB, hD, _, _, _⟩ := exists_saturating_right_subset (by decide : Nat.Prime 5)
    (Finset.univ : Finset (ZMod 5)) Finset.univ (by decide)
  have hc : D.card = 3 := hD
  refine ⟨D, Finset.ssubset_iff_subset_ne.mpr ⟨hDB, ?_⟩, hc⟩
  intro he
  rw [he] at hc
  have hu : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
  omega

/-- An empty input invalidates the claimed bound when the other side is large. -/
theorem nonempty_hypothesis_needed :
    ¬ min 5 ((∅ : Finset (ZMod 5)).card + (Finset.univ : Finset (ZMod 5)).card - 3) ≤
      (productRestrictedSums (∅ : Finset (ZMod 5)) Finset.univ).card := by
  rw [productRestrictedSums_empty_left, Finset.card_empty]
  decide

/-- Even residues modulo eight have no excluded products, yet only four sums. -/
theorem prime_hypothesis_needed :
    ¬ min 8 (2 * ({0, 2, 4, 6} : Finset (ZMod 8)).card - 3) ≤
      (productRestrictedSums ({0, 2, 4, 6} : Finset (ZMod 8)) {0, 2, 4, 6}).card := by
  have he : productRestrictedSums ({0, 2, 4, 6} : Finset (ZMod 8)) {0, 2, 4, 6} = {0, 2, 4, 6} := by
    ext z
    rw [mem_productRestrictedSums]
    revert z
    decide
  rw [he]
  decide

end MathPapers.Examples.ProductRestrictedSums
