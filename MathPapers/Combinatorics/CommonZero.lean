import MathPapers.Combinatorics.AlonTarsi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Units

open MvPolynomial MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.AlonCommonZero

variable {V E J K : Type*} [Field K]

noncomputable def shiftedCoordinates (f : E → V) (r : E → K) (S : Finset E) : MvPolynomial V K :=
  ∏ e ∈ S, (X (f e) - C (r e))

theorem shifted_degree_le (f : E → V) (r : E → K) (S : Finset E) :
    (shiftedCoordinates f r S).totalDegree ≤ S.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  simpa using Finset.sum_le_sum (s := S) (fun i _ =>
    (totalDegree_sub_C_le (X (f i) : MvPolynomial V K) (r i)).trans (totalDegree_X _).le)

theorem shifted_top_coeff (f : E → V) (r : E → K) (S : Finset E) :
    coeff (exponentVector f S) (shiftedCoordinates f r S) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftedCoordinates, exponentVector]
  | insert i S hi ih =>
    have hz : coeff (exponentVector f (insert i S)) (shiftedCoordinates f r S) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change _ < (exponentVector f (insert i S)).degree
      rw [exponentVector_degree, Finset.card_insert_of_not_mem hi]
      exact (shifted_degree_le f r S).trans_lt (Nat.lt_succ_self _)
    rw [show shiftedCoordinates f r (insert i S) = (X (f i) - C (r i)) * shiftedCoordinates f r S by
      simp [shiftedCoordinates, hi], sub_mul, coeff_sub, coeff_C_mul, hz, mul_zero, sub_zero]
    rw [show exponentVector f (insert i S) = Finsupp.single (f i) 1 + exponentVector f S by
      simp [exponentVector, hi], coeff_X_mul, ih]

variable {p : ℕ} [Fact p.Prime] [Fintype J]

/-- The common-zero indicator takes only the values zero and one on the prime field. -/
noncomputable def zeroIndicator (P : J → MvPolynomial V (ZMod p)) : MvPolynomial V (ZMod p) :=
  ∏ j, (1 - (P j) ^ (p-1))

theorem indicator_degree_le (P : J → MvPolynomial V (ZMod p)) :
    (zeroIndicator P).totalDegree ≤ (∑ j, (P j).totalDegree) * (p-1) := by
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (totalDegree_sub _ _).trans ?_
  simp only [totalDegree_one, zero_le, sup_of_le_right]
  exact (totalDegree_pow _ _).trans_eq (Nat.mul_comm _ _)

theorem indicator_at_zero (P : J → MvPolynomial V (ZMod p)) {c : V → ZMod p}
    (hc : ∀ j, eval c (P j) = 0) : eval c (zeroIndicator P) = 1 := by
  have hp : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  simp [zeroIndicator, eval_prod, hc, zero_pow hp.ne']

theorem indicator_nonzero (P : J → MvPolynomial V (ZMod p)) {x : V → ZMod p}
    (h : eval x (zeroIndicator P) ≠ 0) (j : J) : eval x (P j) = 0 := by
  by_contra hj
  apply h
  rw [zeroIndicator, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [ZMod.pow_card_sub_one_eq_one hj]

/-- Alon (1999), Theorem 3.1. The translated product separates the given zero from all
other points of the field grid. -/
theorem theorem_3_1 [Fintype V] (P : J → MvPolynomial V (ZMod p)) (c : V → ZMod p)
    (hdeg : (∑ j, (P j).totalDegree) < Fintype.card V) (hc : ∀ j, eval c (P j) = 0) :
    ∃ x : V → ZMod p, x ≠ c ∧ ∀ j, eval x (P j) = 0 := by
  classical
  let f := Prod.fst (α := V) (β := (ZMod p)ˣ)
  let r (e : V × (ZMod p)ˣ) := c e.1 + ↑e.2
  let D := shiftedCoordinates f r Finset.univ
  let t := exponentVector f Finset.univ
  let F := C (eval c D) * zeroIndicator P - D
  have hp : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  have ht : t.degree = Fintype.card V * (p-1) := by
    simp only [t, exponentVector_degree, Finset.card_univ, Fintype.card_prod, Fintype.card_units, ZMod.card]
  have hlow : (C (eval c D) * zeroIndicator P).totalDegree < t.degree := by
    rw [ht]
    exact (totalDegree_mul _ _).trans_lt (by
      rw [totalDegree_C, zero_add]
      exact (indicator_degree_le P).trans_lt (Nat.mul_lt_mul_of_pos_right hdeg hp))
  have hcoeff : coeff t F ≠ 0 := by
    change coeff t (C _ * zeroIndicator P - D) ≠ 0
    rw [coeff_sub, coeff_eq_zero_of_totalDegree_lt hlow, shifted_top_coeff]
    simp
  have htotal : F.totalDegree = t.degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hcoeff))
    refine (totalDegree_sub _ _).trans (max_le hlow.le ?_)
    change D.totalDegree ≤ t.degree
    rw [show t.degree = (Finset.univ : Finset (V × (ZMod p)ˣ)).card from exponentVector_degree ..]
    exact shifted_degree_le ..
  have hval (i : V) : t i < (Finset.univ : Finset (ZMod p)).card := by
    have hite (v : V) : ((if v=i then p else 0) - if v=i then 1 else 0) =
        (if v=i then p-1 else 0) := by split_ifs <;> omega
    simp [hite, t, exponentVector, f, Finsupp.finset_sum_apply, Finsupp.single_apply, Fintype.sum_prod_type,
      Finset.sum_ite, Fintype.card_units, ZMod.card, Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one]
  obtain ⟨x, _, hx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero F t hcoeff htotal _ hval
  have hxc : x ≠ c := by
    rintro rfl
    exact hx (by simp [F, indicator_at_zero P hc])
  have hD : eval x D = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ c i := Function.ne_iff.mp hxc
    rw [show D = ∏ e : V × (ZMod p)ˣ, (X (f e) - C (r e)) from rfl, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (i, Units.mk0 (x i - c i) (sub_ne_zero.mpr hi)))
    simp [f, r]
  refine ⟨x, hxc, indicator_nonzero P ?_⟩
  intro he
  exact hx (by simp [F, he, hD])

end MathPapers.Combinatorics.AlonCommonZero
