import MathPapers.Combinatorics.AlonTarsi
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Real.Basic

/-! # The permanent lemma and its applications in Alon's Section 8 -/

open MvPolynomial
open MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.AlonPermanent

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

noncomputable def rowForm (A : Matrix ι ι F) (i : ι) : MvPolynomial ι F :=
  ∑ j, C (A i j) * X j

noncomputable def affineProduct (A : Matrix ι ι F) (b : ι → F) : MvPolynomial ι F :=
  ∏ i, (rowForm A i - C (b i))

theorem all_ones_apply (j : ι) : exponentVector id Finset.univ j = 1 := by
  simp [exponentVector, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem squarefree_iff_bijective (f : ι → ι) :
    exponentVector f Finset.univ = exponentVector id Finset.univ ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    refine ⟨?_, rfl⟩
    intro j
    by_contra! hn
    have h' := DFunLike.congr_fun h j
    rw [all_ones_apply, exponentVector_apply, endpointCount] at h'
    simp [Finset.filter_false_of_mem fun e _ => hn e] at h'
  · intro h
    exact (Equiv.ofBijective f h).sum_comp (fun j => Finsupp.single j (1 : ℕ))

omit [Fintype ι] in
theorem product_monomials (f : ι → ι) (a : ι → F) (S : Finset ι) :
    (∏ i ∈ S, C (a i) * X (f i)) = monomial (exponentVector f S) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [exponentVector, monomial_zero']
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, ih, X, C_mul_monomial, mul_one, monomial_mul]
    simp [exponentVector, hi]

theorem linear_product_coefficient (A : Matrix ι ι F) :
    coeff (exponentVector id Finset.univ) (∏ i, rowForm A i) = A.permanent := by
  classical
  simp only [rowForm, Fintype.prod_sum, product_monomials, coeff_sum, coeff_monomial,
    squarefree_iff_bijective]
  rw [← Finset.sum_filter]
  have hp : (Finset.univ.filter (fun f : ι → ι => Function.Bijective f)) =
      Finset.univ.image (fun e : Equiv.Perm ι => (e : ι → ι)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      exact ⟨Equiv.ofBijective f hf, rfl⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective
  rw [hp, Finset.sum_image (fun _ _ _ _ h => Equiv.coe_fn_injective h)]
  exact Matrix.permanent_transpose A

omit [DecidableEq ι] in
theorem rowForm_degree_le (A : Matrix ι ι F) (i : ι) : (rowForm A i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

omit [DecidableEq ι] in
theorem row_subset_degree_le (A : Matrix ι ι F) (S : Finset ι) :
    (∏ i ∈ S, rowForm A i).totalDegree ≤ S.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  simpa using Finset.sum_le_sum (s := S) (fun i _ => rowForm_degree_le A i)

omit [DecidableEq ι] in
theorem affine_degree_le (A : Matrix ι ι F) (b : ι → F) :
    (affineProduct A b).totalDegree ≤ Fintype.card ι := by
  refine (totalDegree_finset_prod _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (totalDegree_sub_C_le (rowForm A i) (b i)).trans (rowForm_degree_le A i))

theorem affine_product_coefficient (A : Matrix ι ι F) (b : ι → F) :
    coeff (exponentVector id Finset.univ) (affineProduct A b) = A.permanent := by
  classical
  simp only [affineProduct, sub_eq_add_neg, ← map_neg, Fintype.prod_add, coeff_sum]
  rw [Finset.sum_eq_single Finset.univ]
  · simpa using linear_product_coefficient A
  · intro S _ hS
    apply coeff_eq_zero_of_totalDegree_lt
    change _ < (exponentVector (id : ι → ι) Finset.univ).degree
    rw [exponentVector_degree, Finset.card_univ, ← map_prod]
    exact (totalDegree_mul _ _).trans_lt (by
      rw [totalDegree_C, add_zero]
      exact (row_subset_degree_le A S).trans_lt ((Finset.card_lt_iff_ne_univ S).mpr hS))
  · simp

/-- Two-element lists over a field, with no restriction on the forbidden vector. -/
theorem lemma_8_1 (A : Matrix ι ι F) (hA : A.permanent ≠ 0) (b : ι → F)
    (S : ι → Finset F) (hS : ∀ i, (S i).card = 2) :
    ∃ x : ι → F, (∀ i, x i ∈ S i) ∧ ∀ i, (∑ j, A i j * x j) ≠ b i := by
  classical
  have hc : coeff (exponentVector id Finset.univ) (affineProduct A b) ≠ 0 := by
    rwa [affine_product_coefficient]
  have hd : (affineProduct A b).totalDegree = (exponentVector (id : ι → ι) Finset.univ).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change _ ≤ (exponentVector (id : ι → ι) Finset.univ).degree
    simpa only [exponentVector_degree, Finset.card_univ] using affine_degree_le A b
  obtain ⟨x, hx, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd S
    (fun i => by rw [all_ones_apply, hS]; decide)
  refine ⟨x, hx, ?_⟩
  simpa [affineProduct, rowForm, eval_prod, eval_sum, Finset.prod_ne_zero_iff, sub_ne_zero] using hp

end MathPapers.Combinatorics.AlonPermanent
