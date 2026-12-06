import MathPapers.Combinatorics.VectorSpaceSums

open scoped Pointwise
open MathPapers.Combinatorics.AlonHopfStiefel MathPapers.Combinatorics.AlonVector

namespace MathPapers.Examples.HopfStiefel

/-- The k=0 endpoint is inside the paper's interval when n<r. -/
theorem signed_endpoint : ¬ hopfStiefelCondition 2 4 1 2 := by decide

theorem characteristic_two : beta 2 2 2 = 2 := beta_at_characteristic (by decide)

theorem same_sizes_characteristic_three : beta 3 2 2 = 3 := by
  rw [beta_eq_iff]
  decide

theorem degree_above_characteristic : beta 2 3 3 = 4 := by
  rw [beta_eq_iff]
  decide

theorem empty_sizes (p r : ℕ) : beta p 0 r = 0 ∧ beta p r 0 = 0 := beta_empty _ _

theorem singleton_sizes {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    beta p 1 r = r ∧ beta p r 1 = r := beta_singleton hp hr

/-- In the zero-dimensional space the whole grid and its sum both have one element. -/
theorem dimension_zero :
    let A := (Finset.univ : Finset (Fin 0 → ZMod 2))
    beta 2 A.card A.card = 1 ∧ (A + A).card = 1 := by
  constructor
  · change beta 2 _ _ = 1
    rw [show (Finset.univ : Finset (Fin 0 → ZMod 2)).card = 1 by decide]
    exact (beta_singleton (by decide : Nat.Prime 2) (by decide : 0 < 1)).1
  · decide

/-- A three-point subset of the binary plane has all four points as sums. -/
theorem binary_plane :
    let A : Finset (ZMod 2 × ZMod 2) := {(0, 0), (1, 0), (0, 1)}
    beta 2 A.card A.card = 4 ∧ A + A = Finset.univ := by
  let A : Finset (ZMod 2 × ZMod 2) := {(0, 0), (1, 0), (0, 1)}
  have hc : A.card = 3 := by decide
  have hβ : beta 2 A.card A.card = 4 := by rw [hc, degree_above_characteristic]
  refine ⟨hβ, Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
  have h := theorem_5_1 (by decide : Nat.Prime 2) A A (by decide) (by decide)
  rw [hβ] at h
  exact h

/-- A concrete infinite ambient vector space needs no dimension bound on the input. -/
theorem sequence_space (A B : Finset (ℕ → ZMod 3)) (hA : A.Nonempty) (hB : B.Nonempty) :
    beta 3 A.card B.card ≤ (by classical exact (A + B).card) := by
  classical
  exact theorem_5_1 (by decide : Nat.Prime 3) A B hA hB

end MathPapers.Examples.HopfStiefel
