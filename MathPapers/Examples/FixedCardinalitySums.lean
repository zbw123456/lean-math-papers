import MathPapers.Combinatorics.FixedCardinalitySums

/-! Boundary, saturation, subtraction and sharpness checks for Theorem 4.6. -/

open MathPapers.Combinatorics.AlonGeneral
open MathPapers.Combinatorics.AlonFixed

namespace MathPapers.Examples.FixedCardinalitySums

/-- The constant-family formula remains valid after natural subtraction reaches zero. -/
theorem greedy_constant_truncation :
    greedySizes (fun _ : Fin 5 => 2) = ![2, 1, 0, 0, 0] := by decide

theorem empty_selection : distinctSumsOfCard (∅ : Finset (ZMod 2)) 0 = {0} :=
  distinctSumsOfCard_zero _

theorem positive_selection_from_empty : distinctSumsOfCard (∅ : Finset (ZMod 2)) 1 = ∅ :=
  distinctSumsOfCard_eq_empty_of_card_lt _ (by simp)

theorem one_element_selection (A : Finset (ZMod 5)) : distinctSumsOfCard A 1 = A :=
  distinctSumsOfCard_one A

/-- At `s=|A|`, there is one sum, rather than one for each permutation. -/
theorem all_elements_selection : distinctSumsOfCard ({0, 1, 3} : Finset (ZMod 5)) 3 = {4} := by
  have h := distinctSumsOfCard_card ({0, 1, 3} : Finset (ZMod 5))
  have hc : ({0, 1, 3} : Finset (ZMod 5)).card = 3 := by decide
  have hs : ∑ x ∈ ({0, 1, 3} : Finset (ZMod 5)), x = 4 := by decide
  simpa only [hc, hs] using h

/-- The integer bound is negative in this oversized, nonempty example. -/
theorem oversized_integer_boundary :
    distinctSumsOfCard ({0, 1} : Finset (ZMod 5)) 3 = ∅ ∧
      (-2 : ℤ) ≤ ((distinctSumsOfCard ({0, 1} : Finset (ZMod 5)) 3).card : ℤ) := by
  constructor
  · exact distinctSumsOfCard_eq_empty_of_card_lt _ (by decide)
  · have h := theorem_4_6 (by decide : Nat.Prime 5) ({0, 1} : Finset (ZMod 5)) (by simp) 3
    exact h

/-- Truncating before adding one would give a false lower bound of one. -/
theorem wrong_natural_subtraction_counterexample :
    ¬ min 5 (3 * ({0, 1} : Finset (ZMod 5)).card - 3 ^ 2 + 1) ≤
      (distinctSumsOfCard ({0, 1} : Finset (ZMod 5)) 3).card := by
  rw [distinctSumsOfCard_eq_empty_of_card_lt _ (by decide), Finset.card_empty]
  decide

theorem nonsaturated_three_sum_bound :
    4 ≤ (distinctSumsOfCard ({0, 1, 2, 3} : Finset (ZMod 7)) 3).card := by
  have h := fixed_cardinality_bound_nat (by decide : Nat.Prime 7)
    ({0, 1, 2, 3} : Finset (ZMod 7)) 3
  exact h

theorem nonsaturated_three_sum_sharp :
    distinctSumsOfCard ({0, 1, 2, 3} : Finset (ZMod 7)) 3 = {3, 4, 5, 6} := by
  ext z
  rw [mem_distinctSumsOfCard_iff_subset]
  revert z
  decide

theorem critical_saturation :
    distinctSumsOfCard ({0, 1, 2, 3, 4} : Finset (ZMod 7)) 3 = Finset.univ := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact saturated_eq_univ _ 3 (by decide)

theorem strict_saturation :
    distinctSumsOfCard (Finset.univ : Finset (ZMod 5)) 3 = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ _ 3 (by decide)

theorem prime_two_exact : distinctSumsOfCard (Finset.univ : Finset (ZMod 2)) 2 = {1} := by
  ext z
  rw [mem_distinctSumsOfCard]
  revert z
  decide

/-- The stronger empty-set interface is consistent with the zero integer bound. -/
theorem empty_set_integer_bound :
    (0 : ℤ) ≤ ((distinctSumsOfCard (∅ : Finset (ZMod 2)) 1).card : ℤ) := by
  exact fixed_cardinality_bound (by decide : Nat.Prime 2) ∅ 1

/-- A subgroup modulo eight still excludes a composite-modulus generalization. -/
theorem composite_modulus_counterexample :
    ¬ min 8 (2 * ({0, 2, 4, 6} : Finset (ZMod 8)).card + 1 - 2 ^ 2) ≤
      (distinctSumsOfCard ({0, 2, 4, 6} : Finset (ZMod 8)) 2).card := by
  have he : distinctSumsOfCard ({0, 2, 4, 6} : Finset (ZMod 8)) 2 = {0, 2, 4, 6} := by
    ext z
    rw [mem_distinctSumsOfCard]
    revert z
    decide
  rw [he]
  decide

end MathPapers.Examples.FixedCardinalitySums
