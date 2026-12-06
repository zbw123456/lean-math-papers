import MathPapers.Combinatorics.DigitInitialSegments

open scoped Pointwise
open MathPapers.Combinatorics.AlonDigit MathPapers.Combinatorics.AlonHopfStiefel

namespace MathPapers.Examples.DigitInitialSegments

theorem empty_left_right {p d s : ℕ} [Fact p.Prime] :
    initial p d 0 + initial p d s = ∅ ∧ initial p d s + initial p d 0 = ∅ := by
  simp [initial]

theorem singleton_left_right {p d s : ℕ} [hp : Fact p.Prime] (hpos : 0 < s) (hs : s ≤ p ^ d) :
    initial p d 1 + initial p d s = initial p d s ∧
      initial p d s + initial p d 1 = initial p d s := by
  have h1 : 1 ≤ p ^ d := pow_pos hp.out.pos _
  rw [initial_add_initial h1 hs, initial_add_initial hs h1,
    (beta_singleton hp.out hpos).1, (beta_singleton hp.out hpos).2]
  exact ⟨rfl, rfl⟩

theorem dimension_zero (p : ℕ) [Fact p.Prime] :
    initial p 0 1 + initial p 0 1 = Finset.univ :=
  full_add_initial (p := p) (d := 0) (s := 1) (by decide) (by simp)

/-- Two low bits wrap to zero under vector addition. -/
theorem binary_carry :
    digits 2 2 1 + digits 2 2 1 = digits 2 2 0 ∧
      digits 2 2 1 + digits 2 2 1 ≠ digits 2 2 2 := by decide

/-- The six-point target is a proper initial segment of the nine-point plane. -/
theorem ternary_partial : initial 3 2 5 + initial 3 2 3 = initial 3 2 6 := by
  have hb : beta 3 5 3 = 6 := by rw [beta_eq_iff]; decide
  rw [initial_add_initial (by decide) (by decide), hb]

theorem binary_saturation : initial 2 2 3 + initial 2 2 3 = Finset.univ := by
  have hb : beta 2 3 3 = 4 := by rw [beta_eq_iff]; decide
  rw [initial_add_initial (by decide) (by decide), hb]
  exact initial_full (p := 2) 2

theorem oversized_input :
    ¬ ∃ A B : Finset (Fin 1 → ZMod 3), A.card = 4 ∧ B.card = 0 ∧
      A + B = initial 3 1 (beta 3 4 0) ∧ (A + B).card = beta 3 4 0 := by
  rw [feasible_iff]
  decide

theorem sequence_space (A B : Finset (ℕ → ZMod 3)) :
    IsLeast {n : ℕ | ∃ C D : Finset (ℕ → ZMod 3),
      C.card = A.card ∧ D.card = B.card ∧ (by classical exact (C + D).card) = n}
      (beta 3 A.card B.card) := by
  classical
  exact minimum_for_inputs (p := 3) A B

end MathPapers.Examples.DigitInitialSegments
