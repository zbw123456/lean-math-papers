import MathPapers.Combinatorics.GreedySharpness

open MathPapers.Combinatorics.AlonDistinct MathPapers.Combinatorics.AlonSharp

namespace MathPapers.Examples.GreedySharpness

/-- Two repeated sizes force shrinking although the witness retains all original sizes. -/
theorem repeated_caps :
    (∀ i : Fin 3, (initial 7 (![4, 4, 2] i)).card = ![4, 4, 2] i) ∧
      (distinctSums (fun i : Fin 3 => initial 7 (![4, 4, 2] i))).card = 4 := by
  constructor
  · intro i
    exact card_initial ((by decide : ∀ j : Fin 3, ![4, 4, 2] j ≤ 7) i)
  · exact initial_exact (by decide : Nat.Prime 7) ![4, 4, 2] (by decide) (by decide) (by decide)

/-- An unsaturated interval of six sums starts at 3 and wraps around in Z/7. -/
theorem wrapped_interval :
    distinctSums (fun i : Fin 3 => initial 7 (![5, 4, 2] i)) = {3, 4, 5, 6, 0, 1} := by
  rw [unsaturated_interval (by decide : Nat.Prime 7) ![5, 4, 2]
    (by decide) (by decide) (by decide) (by decide)]
  decide

theorem threshold_equality :
    distinctSums (fun i : Fin 3 => initial 7 (![5, 4, 3] i)) = Finset.univ := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact saturated_univ _ (by decide) (by decide) (by decide) (by decide)

theorem strictly_saturated :
    distinctSums (fun _ : Fin 3 => initial 5 5) = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_univ (fun _ : Fin 3 => 5) (fun _ _ _ => le_rfl)
    (by decide) (by decide) (by decide)

theorem full_length_prime_two :
    distinctSums (fun _ : Fin 2 => initial 2 2) = {1} := by
  rw [unsaturated_interval (by decide : Nat.Prime 2) (fun _ : Fin 2 => 2)
    (fun _ _ _ => le_rfl) (by decide) (by decide) (by decide)]
  decide

theorem single_coordinate {p b : ℕ} (hb : b ≤ p) :
    (distinctSums (fun _ : Fin 1 => initial p b)).card = b := by
  rw [MathPapers.Combinatorics.AlonGeneral.distinctSums_single_family, card_initial hb]

/-- Every size is positive, yet the last two representatives would both have to be zero. -/
theorem zero_greedy_tail :
    distinctSums (fun i : Fin 3 => initial 7 (![5, 1, 1] i)) = ∅ :=
  infeasible_empty ![5, 1, 1] (by decide) (by decide) (by decide)

end MathPapers.Examples.GreedySharpness
