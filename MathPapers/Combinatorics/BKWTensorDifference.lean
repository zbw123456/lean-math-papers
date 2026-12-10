import MathPapers.Combinatorics.AlonTarsi

/-! Tensor products of coordinate-dependent integer moment formulas extract a top coefficient. -/
namespace MathPapers.Combinatorics.BKWTensorDifference

open Finset MvPolynomial
open scoped BigOperators

variable {V : Type*} {J : V → Type*} [Fintype V] [DecidableEq V] [∀ i, Fintype (J i)]
variable (point : ∀ i, J i → ℤ) (weight : ∀ i, J i → ℤ) (leading : V → ℤ)
variable (d : V →₀ ℕ) (moment : ∀ i k, k ≤ d i →
  (∑ j, weight i j * point i j ^ k) = if k = d i then leading i else 0)

include moment

theorem grid_moment (s : V →₀ ℕ)
    (hs : ∑ i, s i ≤ ∑ i, d i) :
    (∑ c : ∀ i, J i, (∏ i, weight i (c i)) * ∏ i, point i (c i) ^ s i) =
      if s = d then ∏ i, leading i else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => weight i j * point i j ^ s i)]
  split
  · rename_i eq
    subst s
    exact prod_congr rfl fun i _ => by rw [moment i _ le_rfl,if_pos rfl]
  · rename_i ne
    have low : ∃ i, s i < d i := by
      by_contra! h
      have high : ∃ i, d i < s i := by
        by_contra! other
        exact ne (DFunLike.ext _ _ fun i => Nat.le_antisymm (other i) (h i))
      obtain ⟨i,hi⟩ := high
      exact (not_lt_of_ge hs) (sum_lt_sum (s := (univ : Finset V)) (fun k _ => h k) ⟨i,mem_univ _,hi⟩)
    obtain ⟨i,hi⟩ := low
    exact prod_eq_zero (mem_univ i) (by rw [moment i _ hi.le,if_neg hi.ne])

theorem coefficient     (P : MvPolynomial V ℤ) (hd : P.totalDegree ≤ ∑ i, d i) :
    (∑ c : ∀ i, J i, (∏ i, weight i (c i)) * eval (fun i => point i (c i)) P) =
      P.coeff d * ∏ i, leading i := by
  simp_rw [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  have term (s : V →₀ ℕ) (hm : s ∈ P.support) :
      (∑ c : ∀ i, J i, (∏ i, weight i (c i)) * (P.coeff s * ∏ i, point i (c i) ^ s i)) =
        P.coeff s * (if s = d then ∏ i, leading i else 0) := by
    have h := (le_totalDegree hm).trans hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    simp_rw [mul_left_comm (∏ _, _) (P.coeff s), ← Finset.mul_sum]
    rw [grid_moment point weight leading d moment _ h]
  rw [Finset.sum_congr rfl term,Finset.sum_eq_single d]
  · simp
  · intro s _ ne; simp [ne]
  · intro absent; simp [not_mem_support_iff.mp absent]

end MathPapers.Combinatorics.BKWTensorDifference
