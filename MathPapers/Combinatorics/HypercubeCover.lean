import MathPapers.Combinatorics.RegularSubgraph
import Mathlib.Data.Real.Basic

/-! # Alon's polynomial proof of the punctured cube covering theorem

A proper real affine hyperplane is specified by its equation with nonzero normal.
The origin indicator is normalized by the product of the affine factors at zero.
-/

open MvPolynomial
open MathPapers.Combinatorics.AlonGraph

namespace MathPapers.Combinatorics.AlonCube

variable {n m : ℕ}

structure Hyperplane (n : ℕ) where
  normal : Fin n → ℝ
  normal_ne_zero : normal ≠ 0
  offset : ℝ

def IsVertex (x : Fin n → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

def LiesOn (H : Hyperplane n) (x : Fin n → ℝ) : Prop :=
  ∑ i, H.normal i * x i = H.offset

def CoversExcept (H : Fin m → Hyperplane n) (w : Fin n → ℝ) : Prop :=
  IsVertex w ∧ (∀ j, ¬ LiesOn (H j) w) ∧
    ∀ x, IsVertex x → x ≠ w → ∃ j, LiesOn (H j) x

/-- Reflect the coordinates in which the missing vertex has bit one. -/
noncomputable def flip (w x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if w i = 1 then 1 - x i else x i

theorem flip_involutive (w : Fin n → ℝ) : Function.Involutive (flip w) := by
  intro x
  funext i
  by_cases h : w i = 1 <;> simp [flip, h]

theorem flip_vertex (w : Fin n → ℝ) {x : Fin n → ℝ} (hx : IsVertex x) :
    IsVertex (flip w x) := by
  intro i
  rcases hx i with h | h <;> by_cases hw : w i = 1 <;> simp [flip, hw, h]

theorem flip_zero {w : Fin n → ℝ} (hw : IsVertex w) : flip w 0 = w := by
  funext i
  rcases hw i with h | h <;> simp [flip, h]

/-- Pull an affine equation back along the reflection; opposite signs are used on reflected axes. -/
noncomputable def pullbackPlane (w : Fin n → ℝ) (H : Hyperplane n) : Hyperplane n where
  normal i := if w i = 1 then -H.normal i else H.normal i
  normal_ne_zero := by
    intro h
    apply H.normal_ne_zero
    funext i
    have hi := congrFun h i
    by_cases hw : w i = 1 <;> simpa [hw] using hi
  offset := H.offset - ∑ i, H.normal i * w i

theorem liesOn_pullback {w : Fin n → ℝ} (hw : IsVertex w) (H : Hyperplane n) (x : Fin n → ℝ) :
    LiesOn (pullbackPlane w H) x ↔ LiesOn H (flip w x) := by
  have hsum : ∑ i, H.normal i * flip w x i =
      (∑ i, (pullbackPlane w H).normal i * x i) + ∑ i, H.normal i * w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hw i with h | h <;> simp [flip, pullbackPlane, h]
    ring
  unfold LiesOn
  rw [hsum]
  exact eq_sub_iff_add_eq

theorem cover_at_origin {H : Fin m → Hyperplane n} {w : Fin n → ℝ} (h : CoversExcept H w) :
    CoversExcept (fun j => pullbackPlane w (H j)) 0 := by
  obtain ⟨hw, hmiss, hcover⟩ := h
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro j hj
    exact hmiss j (flip_zero hw ▸ (liesOn_pullback hw _ _).mp hj)
  · intro x hx hne
    have hd : flip w x ≠ w := by
      intro he
      exact hne ((flip_involutive w).injective (he.trans (flip_zero hw).symm))
    obtain ⟨j, hj⟩ := hcover _ (flip_vertex w hx) hd
    exact ⟨j, (liesOn_pullback hw _ _).mpr hj⟩

/-- The factor (a,x)-b representing an affine hyperplane. -/
noncomputable def affineFactor (H : Hyperplane n) : MvPolynomial (Fin n) ℝ :=
  (∑ i, C (H.normal i) * X i) - C H.offset

noncomputable def factorProduct (H : Fin m → Hyperplane n) : MvPolynomial (Fin n) ℝ :=
  ∏ j, affineFactor (H j)

noncomputable def originScale (H : Fin m → Hyperplane n) : ℝ := ∏ j, -(H j).offset

noncomputable def coverPolynomial (H : Fin m → Hyperplane n) : MvPolynomial (Fin n) ℝ :=
  C (originScale H) * originProduct ℝ Finset.univ - factorProduct H

theorem eval_affineFactor (H : Hyperplane n) (x : Fin n → ℝ) :
    eval x (affineFactor H) = (∑ i, H.normal i * x i) - H.offset := by
  simp [affineFactor, eval_sum]

theorem factorProduct_degree_le (H : Fin m → Hyperplane n) :
    (factorProduct H).totalDegree ≤ m := by
  calc
    _ ≤ ∑ j, (affineFactor (H j)).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ _j : Fin m, 1 := by
      refine Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans ?_
      exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    _ = _ := by simp

theorem originScale_ne_zero {H : Fin m → Hyperplane n} (hmiss : ∀ j, ¬ LiesOn (H j) 0) :
    originScale H ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr ?_
  intro he
  exact hmiss j (by simp [LiesOn, he])

theorem factorProduct_at_origin (H : Fin m → Hyperplane n) :
    eval 0 (factorProduct H) = originScale H := by
  rw [factorProduct, eval_prod]
  simp only [eval_affineFactor, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, originScale]

theorem coverPolynomial_eval_zero (H : Fin m → Hyperplane n) :
    eval 0 (coverPolynomial H) = 0 := by
  rw [coverPolynomial, map_sub, map_mul, eval_C, factorProduct_at_origin, originProduct, eval_prod]
  simp

/-- In the paper's factors (Xᵢ−1), matching the two values at zero fixes the sign. -/
theorem normalized_indicator (H : Fin m → Hyperplane n) :
    C (originScale H) * originProduct ℝ Finset.univ =
      C ((-1 : ℝ) ^ (n + m) * ∏ j, (H j).offset) *
        ∏ i : Fin n, (X i - 1 : MvPolynomial (Fin n) ℝ) := by
  have hind : originProduct ℝ (Finset.univ : Finset (Fin n)) =
      (-1 : MvPolynomial (Fin n) ℝ) ^ n * ∏ i : Fin n, (X i - 1) := by
    calc
      _ = ∏ i : Fin n, -(X i - 1 : MvPolynomial (Fin n) ℝ) := by
        apply Finset.prod_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [hind, originScale, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, pow_add]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

theorem coverPolynomial_coeff {H : Fin m → Hyperplane n} (hm : m < n) :
    coeff (edgeExponent Finset.univ) (coverPolynomial H) =
      (-1 : ℝ) ^ (n + m) * ∏ j, (H j).offset := by
  have hz : coeff (edgeExponent Finset.univ) (factorProduct H) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change _ < (edgeExponent (Finset.univ : Finset (Fin n))).degree
    simpa [edgeExponent_degree] using (factorProduct_degree_le H).trans_lt hm
  rw [coverPolynomial, coeff_sub, hz, sub_zero, coeff_C_mul, originProduct_coeff,
    originScale, Finset.prod_neg, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, pow_add]
  ring

theorem boolean_nonzero {H : Fin m → Hyperplane n} (hm : m < n)
    (hmiss : ∀ j, ¬ LiesOn (H j) 0) :
    ∃ x : Fin n → ℝ, IsVertex x ∧ eval x (coverPolynomial H) ≠ 0 := by
  have hc : coeff (edgeExponent Finset.univ) (coverPolynomial H) ≠ 0 := by
    rw [coverPolynomial_coeff hm]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    have hs := originScale_ne_zero hmiss
    rw [originScale, Finset.prod_neg] at hs
    exact right_ne_zero_of_mul hs
  have hd : (coverPolynomial H).totalDegree = (edgeExponent (Finset.univ : Finset (Fin n))).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change _ ≤ (edgeExponent (Finset.univ : Finset (Fin n))).degree
    simp only [edgeExponent_degree, Finset.card_univ, Fintype.card_fin]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
      ((factorProduct_degree_le H).trans hm.le))
    simpa [totalDegree_C] using originProduct_degree_le (R := ℝ) (Finset.univ : Finset (Fin n))
  obtain ⟨x, hx, hP⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd
    (fun _ => ({0, 1} : Finset ℝ)) (fun _ => by simp [edgeExponent_univ_apply, zero_ne_one])
  exact ⟨x, fun i => by simpa using hx i, hP⟩

theorem coverPolynomial_vanishes {H : Fin m → Hyperplane n} (h : CoversExcept H 0)
    {x : Fin n → ℝ} (hx : IsVertex x) : eval x (coverPolynomial H) = 0 := by
  by_cases hzero : x = 0
  · subst x
    exact coverPolynomial_eval_zero H
  obtain ⟨i, hi⟩ : ∃ i, x i = 1 := by
    by_contra! hn
    exact hzero (funext fun i => (hx i).resolve_right (hn i))
  obtain ⟨j, hj⟩ := h.2.2 x hx hzero
  have hfirst : eval x (originProduct ℝ Finset.univ) = 0 := by
    rw [originProduct, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hsecond : eval x (factorProduct H) = 0 := by
    rw [factorProduct, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_affineFactor]; exact sub_eq_zero.mpr hj)
  simp [coverPolynomial, hfirst, hsecond]

theorem origin_bound {H : Fin m → Hyperplane n} (h : CoversExcept H 0) : n ≤ m := by
  by_contra! hlt
  obtain ⟨x, hx, hne⟩ := boolean_nonzero hlt h.2.1
  exact hne (coverPolynomial_vanishes h hx)

/-- Alon (1999), Theorem 6.3, for any specified uncovered vertex. -/
theorem theorem_6_3 {H : Fin m → Hyperplane n} {w : Fin n → ℝ} (h : CoversExcept H w) :
    n ≤ m := origin_bound (cover_at_origin h)

/-- The coordinate face opposite w in direction i. -/
noncomputable def oppositeFace (w : Fin n → ℝ) (i : Fin n) : Hyperplane n where
  normal k := if k = i then 1 else 0
  normal_ne_zero := by
    intro h
    have hi := congrFun h i
    simp at hi
  offset := 1 - w i

theorem liesOn_oppositeFace (w x : Fin n → ℝ) (i : Fin n) :
    LiesOn (oppositeFace w i) x ↔ x i = 1 - w i := by
  simp [oppositeFace, LiesOn, ite_mul]

theorem oppositeFaces_cover {w : Fin n → ℝ} (hw : IsVertex w) :
    CoversExcept (oppositeFace w) w := by
  refine ⟨hw, ?_, ?_⟩
  · intro i h
    have he := (liesOn_oppositeFace w w i).mp h
    rcases hw i with hi | hi <;> norm_num [hi] at he
  · intro x hx hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ w i := by
      by_contra! he
      exact hne (funext he)
    refine ⟨i, (liesOn_oppositeFace w x i).mpr ?_⟩
    rcases hx i with h | h <;> rcases hw i with k | k <;> simp_all

theorem least_cover_size {w : Fin n → ℝ} (hw : IsVertex w) :
    IsLeast {m : ℕ | ∃ H : Fin m → Hyperplane n, CoversExcept H w} n := by
  refine ⟨⟨oppositeFace w, oppositeFaces_cover hw⟩, ?_⟩
  rintro _ ⟨H, hH⟩
  exact theorem_6_3 hH

end MathPapers.Combinatorics.AlonCube
