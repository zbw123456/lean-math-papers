import MathPapers.Combinatorics.GeneralRestrictedSums

/-! Recurrence, exact-total shrinking, saturation and boundary checks for Theorem 4.5. -/

open scoped BigOperators
open MathPapers.Combinatorics.AlonDistinct
open MathPapers.Combinatorics.AlonGeneral

namespace MathPapers.Examples.GeneralRestrictedSums

theorem repeated_sizes_and_small_tail : greedySizes ![6, 6, 2] = ![6, 5, 2] := by
  decide

theorem zero_tail_has_no_positive_profile :
    ¬ ∃ d : Fin 2 → ℕ, StrictAnti d ∧ (∀ i, 0 < d i) ∧ ∀ i, d i ≤ (![1, 1] i) := by
  rw [← greedySizes_last_pos_iff]
  decide

/-- Zero greedy tail does not rule out distinct representatives in disjoint singletons. -/
theorem zero_tail_can_still_have_a_sum :
    distinctSums ![({0} : Finset (ZMod 2)), {1}] = {1} := by
  ext z
  rw [mem_distinctSums]
  revert z
  decide

theorem empty_coordinate_boundary :
    distinctSums ![({0, 1} : Finset (ZMod 2)), ∅] = ∅ :=
  distinctSums_of_empty_coordinate _ 1 rfl

theorem one_set_boundary (A : Finset (ZMod 2)) :
    distinctSums (fun _ : Fin 1 => A) = A := distinctSums_single_family A

/-- The generic empty-family extension has the unique empty sum. -/
theorem empty_family_boundary :
    distinctSums (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Finset (ZMod 2)) = {0} := by
  ext z
  rw [mem_distinctSums]
  revert z
  decide

/-- An intermediate total, not only an endpoint, is selected under the original sizes. -/
theorem exact_total_shrinking :
    ∃ e : Fin 3 → ℕ, StrictAnti e ∧ (∀ i, 0 < e i) ∧
      (∀ i, e i ≤ (![6, 4, 2] i)) ∧ ∑ i, e i = 10 := by
  exact exists_profile_sum ![6, 4, 2] (by decide) (by decide) 10 (by decide) (by decide)

/-- Repeated input sizes are allowed: the selected profile is `4,3,2`. -/
theorem nonsaturated_three_set_bound :
    4 ≤ (distinctSums (fun _ : Fin 3 => ({0, 1, 2, 3} : Finset (ZMod 7)))).card := by
  have h := greedy_sum_bound (by decide : Nat.Prime 7)
    (fun _ : Fin 3 => ({0, 1, 2, 3} : Finset (ZMod 7))) (by decide)
  exact h

/-- At the threshold, the distinct size profile `5,4,1` has total `p+6-1`. -/
theorem critical_saturation :
    distinctSums ![(Finset.univ : Finset (ZMod 5)), {0, 1, 2, 3}, {0}] = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ_of_profile _ ![5, 4, 1] (by decide) (by decide) (by decide) (by decide)

/-- Total `12` must shrink to `10`; all three original sets have equal cardinality. -/
theorem strict_saturation :
    distinctSums (fun _ : Fin 3 => (Finset.univ : Finset (ZMod 5))) = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ_of_profile _ ![5, 4, 3] (by decide) (by decide) (by decide) (by decide)

/-- The full-length case `n=p=2` is admissible and has lower bound one. -/
theorem prime_two_full_length :
    1 ≤ (distinctSums (fun _ : Fin 2 => (Finset.univ : Finset (ZMod 2)))).card := by
  have h := greedy_sum_bound (by decide : Nat.Prime 2)
    (fun _ : Fin 2 => (Finset.univ : Finset (ZMod 2))) (by decide)
  exact h

theorem too_many_coordinates {p k : ℕ} (hp : p.Prime) (hpk : p < k + 1)
    (A : Fin (k + 1) → Finset (ZMod p)) :
    ¬ 0 < greedySizes (fun i => (A i).card) (Fin.last k) := by
  intro h
  exact (not_le_of_gt hpk) (family_length_le_prime hp A h)

/-- Exercise the paper-facing integer statement, including its ordering assumptions. -/
theorem integer_three_set_bound :
    (4 : ℤ) ≤ ((distinctSums (fun _ : Fin 3 => ({0, 1, 2, 3} : Finset (ZMod 7)))).card : ℤ) := by
  have h := theorem_4_5 (by decide : Nat.Prime 7)
    (fun _ : Fin 3 => ({0, 1, 2, 3} : Finset (ZMod 7)))
    (by decide) (fun _ _ _ => le_rfl) (by decide)
  exact h

end MathPapers.Examples.GeneralRestrictedSums
