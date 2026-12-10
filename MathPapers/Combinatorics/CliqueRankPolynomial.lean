import MathPapers.Combinatorics.AlonTarsi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A determinant form of the clique-transitive orientation criterion.
Each clique permutes its distinct local ranks. The signs in its determinant
implement the cancellation of nontransitive orientations. -/
namespace MathPapers.Combinatorics.CliqueRankPolynomial

open Finset MvPolynomial
open scoped BigOperators
variable {I V : Type*} [Fintype I] {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
variable (node : ∀ i, K i → V) (rank : ∀ i, K i → ℕ)

abbrev Orders (K : I → Type*) := ∀ i, Equiv.Perm (K i)

noncomputable def powers (p : Orders K) : V →₀ ℕ :=
  ∑ i, ∑ j, Finsupp.single (node i j) (rank i (p i j))

def signs (p : Orders K) : ℤ := ∏ i, (Equiv.Perm.sign (p i) : ℤˣ).val

noncomputable def polynomial : MvPolynomial V ℤ :=
  by classical exact ∑ p : Orders K, monomial (powers node rank p) (signs p)

omit [∀ i, DecidableEq (K i)] in
theorem powers_degree (p : Orders K) : (powers node rank p).degree = ∑ i, ∑ j, rank i j := by
  classical
  let deg : (V →₀ ℕ) →+ ℕ := ⟨⟨Finsupp.degree,Finsupp.degree_zero⟩,Finsupp.degree_add⟩
  change deg (∑ i, ∑ j, Finsupp.single (node i j) (rank i (p i j))) = _
  simp only [map_sum]
  change (∑ i, ∑ j, (Finsupp.single (node i j) (rank i (p i j))).degree) = _
  simp only [Finsupp.degree_single]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (p i) (rank i)

theorem unique_coefficient (p : Orders K)
    (unique : ∀ q, powers node rank q = powers node rank p → q = p) :
    coeff (powers node rank p) (polynomial node rank) = signs p := by
  classical
  rw [polynomial,coeff_sum,Finset.sum_eq_single p]
  · simp
  · intro q _ ne
    rw [coeff_monomial,if_neg (fun eq => ne (unique q eq))]
  · simp

theorem eval_factors (x : V → ℤ) :
    eval x (polynomial node rank) =
      ∏ i, Matrix.det (fun j k : K i => x (node i k) ^ rank i j) := by
  classical
  simp only [polynomial,map_sum,eval_monomial,Matrix.det_apply',Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  simp only [powers, ← Finsupp.prod_finset_sum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
    Finsupp.prod_single_index (pow_zero _), signs, ← Finset.prod_mul_distrib]
  simp only [Finsupp.prod_single_index (h := fun a b => x a ^ b) (pow_zero _),Int.cast_id]

theorem choose [Fintype V] (L : V → Finset ℤ) (p : Orders K)
    (unique : ∀ q, powers node rank q = powers node rank p → q = p)
    (large : ∀ v, powers node rank p v < (L v).card) :
    ∃ x : V → ℤ, (∀ v, x v ∈ L v) ∧ ∀ i, Function.Injective (fun j => x (node i j)) := by
  classical
  have hc : coeff (powers node rank p) (polynomial node rank) ≠ 0 := by
    rw [unique_coefficient node rank p unique]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (Equiv.Perm.sign (p i)).ne_zero
  have hd : (polynomial node rank).totalDegree = (powers node rank p).degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr hc))
    apply totalDegree_finsetSum_le
    intro q _
    exact (totalDegree_monomial_le ..).trans (by change (powers node rank q).degree ≤ (powers node rank p).degree; rw [powers_degree,powers_degree])
  obtain ⟨x,hx,nonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd L large
  rw [eval_factors, Finset.prod_ne_zero_iff] at nonzero
  refine ⟨x,hx,fun i j k eq => ?_⟩
  exact Classical.byContradiction fun h => nonzero i (mem_univ _)
    (Matrix.det_zero_of_column_eq h (fun l => congrArg (· ^ rank i l) eq))

end MathPapers.Combinatorics.CliqueRankPolynomial
