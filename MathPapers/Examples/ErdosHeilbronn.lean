import MathPapers.Combinatorics.ErdosHeilbronn

/-! Small-cardinality boundaries, saturation, sharpness, and primality for Theorem 4.3. -/

open MathPapers.Combinatorics.AlonErdosHeilbronn

namespace MathPapers.Examples.ErdosHeilbronn

/-- The natural-number extension includes the empty set, with no distinct pair. -/
theorem empty_set_boundary :
    restrictedPairSums (∅ : Finset (ZMod 2)) ∅ = ∅ :=
  restrictedPairSums_self_of_card_le_one _ (by simp)

/-- The paper's singleton lower bound is `-1`; the restricted sumset is empty. -/
theorem singleton_integer_boundary :
    (restrictedPairSums ({2} : Finset (ZMod 5)) {2}).card = 0 ∧
      (-1 : ℤ) ≤ ((restrictedPairSums ({2} : Finset (ZMod 5)) {2}).card : ℤ) := by
  constructor
  · rw [restrictedPairSums_self_of_card_le_one _ (by simp)]
    rfl
  · have h := theorem_4_3 (by decide : Nat.Prime 5) ({2} : Finset (ZMod 5)) (by simp)
    rw [Finset.card_singleton, Nat.cast_one] at h
    have he : min ((5 : ℕ) : ℤ) (2 * 1 - 3) = -1 := by decide
    rw [he] at h
    exact h

/-- Over the prime two, even the full set has only one restricted sum, not two. -/
theorem prime_two_exact :
    restrictedPairSums (Finset.univ : Finset (ZMod 2)) Finset.univ = {1} := by
  ext z
  rw [mem_restrictedPairSums]
  revert z
  decide

/-- Apply the erased-point reduction in the nonsaturated range. -/
theorem sparse_bound_mod_eleven :
    5 ≤ (restrictedPairSums ({0, 1, 2, 3} : Finset (ZMod 11)) {0, 1, 2, 3}).card := by
  have h := bound_of_small_card (by decide : Nat.Prime 11)
    ({0, 1, 2, 3} : Finset (ZMod 11)) (by decide) (by decide)
  exact h

/-- The short interval attains the lower bound `2 * 4 - 3 = 5`. -/
theorem sparse_bound_sharp :
    restrictedPairSums ({0, 1, 2, 3} : Finset (ZMod 11)) {0, 1, 2, 3} = {1, 2, 3, 4, 5} := by
  ext z
  rw [mem_restrictedPairSums]
  revert z
  decide

/-- Saturation includes equality at the threshold `2 * |A| - 3 = p`. -/
theorem critical_saturation_mod_five :
    restrictedPairSums ({0, 1, 2, 3} : Finset (ZMod 5)) {0, 1, 2, 3} = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ _ (by decide)

/-- Above the threshold the reduction uses a strictly smaller subset. -/
theorem strict_saturation_mod_seven :
    restrictedPairSums ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)) {0, 1, 2, 3, 4, 5} =
      Finset.univ := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact saturated_eq_univ _ (by decide)

/-- The shrinking lemma really supplies five points inside a six-point set. -/
theorem proper_subset_reduction :
    ∃ B ⊂ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)), B.card = 5 := by
  obtain ⟨B, hBA, hB, _, _⟩ := exists_saturating_subset (by decide : Nat.Prime 7)
    ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)) (by decide)
  have hBfive : B.card = 5 := hB
  refine ⟨B, ?_, hBfive⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hBA, ?_⟩
  intro he
  rw [he] at hBfive
  have hn : ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)).card = 6 := by decide
  omega

/-- A subgroup modulo eight shows why the prime hypothesis cannot be dropped. -/
theorem composite_modulus_counterexample :
    ¬ min 8 (2 * ({0, 2, 4, 6} : Finset (ZMod 8)).card - 3) ≤
      (restrictedPairSums ({0, 2, 4, 6} : Finset (ZMod 8)) {0, 2, 4, 6}).card := by
  have he : restrictedPairSums ({0, 2, 4, 6} : Finset (ZMod 8)) {0, 2, 4, 6} = {0, 2, 4, 6} := by
    ext z
    rw [mem_restrictedPairSums]
    revert z
    decide
  rw [he]
  decide

end MathPapers.Examples.ErdosHeilbronn
