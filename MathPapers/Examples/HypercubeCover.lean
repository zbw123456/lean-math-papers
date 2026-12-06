import MathPapers.Combinatorics.HypercubeCover

open MvPolynomial MathPapers.Combinatorics.AlonCube

namespace MathPapers.Examples.HypercubeCover

/-- With the exponent and subtraction printed on p. 12, the origin value is −2Q(0). -/
theorem printed_sign_at_origin {n m : ℕ} (H : Fin m → Hyperplane n) :
    eval 0 (C ((-1 : ℝ) ^ (n + m + 1) * ∏ j, (H j).offset) *
        (∏ i : Fin n, (X i - 1 : MvPolynomial (Fin n) ℝ)) - factorProduct H) =
      -2 * originScale H := by
  have hs : (-1 : ℝ) ^ (n + m + 1) * (∏ j, (H j).offset) =
      -((-1 : ℝ) ^ (n + m) * ∏ j, (H j).offset) := by rw [pow_succ]; ring
  have h := coverPolynomial_eval_zero H
  rw [coverPolynomial, map_sub, sub_eq_zero, factorProduct_at_origin] at h
  rw [hs, map_neg, neg_mul, ← normalized_indicator, map_sub, map_neg, h, factorProduct_at_origin]
  ring

theorem dimension_zero (w : Fin 0 → ℝ) :
    IsLeast {m : ℕ | ∃ H : Fin m → Hyperplane 0, CoversExcept H w} 0 :=
  least_cover_size (n := 0) (w := w) (fun i => Fin.elim0 i)

theorem no_planes_in_positive_dimension {n : ℕ} (hn : 0 < n)
    (H : Fin 0 → Hyperplane n) (w : Fin n → ℝ) : ¬ CoversExcept H w :=
  fun h => (Nat.not_le_of_gt hn) (theorem_6_3 h)

theorem one_dimension_missing_one :
    CoversExcept (oppositeFace (fun _ : Fin 1 => (1 : ℝ))) (fun _ => 1) :=
  oppositeFaces_cover (fun _ => Or.inr rfl)

/-- Flip only the first coordinate of the oblique line 2x + 3y = 7. -/
noncomputable def obliqueLine : Hyperplane 2 where
  normal i := if i = 0 then 2 else 3
  normal_ne_zero := by
    intro h
    have hi := congrFun h 0
    norm_num at hi
  offset := 7

theorem oblique_pullback :
    let w := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0
    let H := pullbackPlane w obliqueLine
    H.normal 0 = -2 ∧ H.normal 1 = 3 ∧ H.offset = 5 := by
  norm_num [pullbackPlane, obliqueLine, Fin.sum_univ_two]

theorem mixed_vertex_exact :
    let w := fun i : Fin 3 => if i = 1 then (0 : ℝ) else 1
    CoversExcept (oppositeFace w) w ∧
      ∀ (m : ℕ) (H : Fin m → Hyperplane 3), CoversExcept H w → 3 ≤ m := by
  dsimp only
  refine ⟨oppositeFaces_cover ?_, fun _ _ h => theorem_6_3 h⟩
  intro i
  by_cases hi : i = 1 <;> simp [hi]

/-- Two parallel planes cover every vertex of the three-cube when a missed point is not required. -/
theorem full_cover_by_two :
    ∃ H : Fin 2 → Hyperplane 3, ∀ x, IsVertex x → ∃ j, LiesOn (H j) x := by
  refine ⟨fun j => oppositeFace (fun _ => if j = 0 then (1 : ℝ) else 0) 0, ?_⟩
  intro x hx
  rcases hx 0 with h | h
  · exact ⟨0, (liesOn_oppositeFace _ _ _).mpr (by simp [h])⟩
  · exact ⟨1, (liesOn_oppositeFace _ _ _).mpr (by norm_num [h])⟩

end MathPapers.Examples.HypercubeCover
