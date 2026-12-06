import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Set.Card

/-! Alon's statements for arbitrary color sets and for coefficients in a subring.
The finite-grid vanishing theorem and monic division are from mathlib. -/
open MvPolynomial Finsupp MonomialOrder
open scoped BigOperators

namespace MathPapers.Combinatorics.AlonFoundations

variable {V R K : Type*} [Finite V] [CommRing R] [Field K]

omit [Field K] in
theorem finite_selection (S : Set K) (t : ℕ) (ht : (t : ℕ∞) < S.encard) :
    ∃ T : Finset K, ↑T ⊆ S ∧ t < T.card := by
  have h : ((t+1 : ℕ) : ℕ∞) ≤ S.encard := by
    simpa only [Nat.cast_succ, ENat.add_one_le_iff (ENat.coe_ne_top t)] using ht
  obtain ⟨U, hU, hc⟩ := Set.exists_subset_encard_eq h
  have hu : U.Finite := Set.encard_lt_top_iff.mp (hc.trans_lt (WithTop.coe_lt_top _))
  refine ⟨hu.toFinset, by simpa using hU, ?_⟩
  rw [hu.encard_eq_coe_toFinset_card] at hc
  exact (Nat.lt_succ_self t).trans_le (by exact_mod_cast hc.ge)

theorem lemma_2_1 (P : MvPolynomial V K) (S : V → Set K)
    (hd : ∀ i, ((P.degreeOf i : ℕ) : ℕ∞) < (S i).encard)
    (hf : ∀ x : V → K, (∀ i, x i ∈ S i) → eval x P = 0) : P = 0 := by
  choose T hT hcard using fun i => finite_selection (S i) (P.degreeOf i) (hd i)
  exact eq_zero_of_eval_zero_at_prod_finset P T hcard (fun x hx => hf x (fun i => hT i (hx i)))

theorem theorem_1_2 (P : MvPolynomial V K) (t : V →₀ ℕ) (ht : P.coeff t ≠ 0)
    (hd : P.totalDegree = t.degree) (S : V → Set K)
    (hS : ∀ i, (t i : ℕ∞) < (S i).encard) :
    ∃ x : V → K, (∀ i, x i ∈ S i) ∧ eval x P ≠ 0 := by
  choose T hT hcard using fun i => finite_selection (S i) (t i) (hS i)
  obtain ⟨x, hx, h⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P t ht hd T hcard
  exact ⟨x, fun i => hT i (hx i), h⟩

/-- The coefficients of the generators and the dividend are in R. Individual grid roots
are allowed to belong only to K. A zero multiplier is permitted at every coordinate. -/
theorem theorem_1_1 (φ : R →+* K) (hi : Function.Injective φ) (S : V → Finset K)
    (hne : ∀ i, (S i).Nonempty) (g : V → MvPolynomial V R)
    (hg : ∀ i, map φ (g i) = ∏ a ∈ S i, (X i - C a))
    (f : MvPolynomial V R)
    (hf : ∀ x : V → K, (∀ i, x i ∈ S i) → eval x (map φ f) = 0) :
    ∃ h : V →₀ MvPolynomial V R,
      f = linearCombination (MvPolynomial V R) g h ∧
      ∀ i, h i ≠ 0 → (h i).totalDegree + (S i).card ≤ f.totalDegree := by
  classical
  letI : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  have degmap (P : MvPolynomial V R) : degLex.degree (map φ P) = degLex.degree P := by
    simp only [MonomialOrder.degree, support_map_of_injective P hi]
  have monic (i : V) : degLex.Monic (g i) := by
    apply hi
    change φ ((g i).coeff (degLex.degree (g i))) = φ 1
    rw [← coeff_map, ← degmap, map_one, hg]
    exact MonomialOrder.Monic.prod (fun a _ => degLex.monic_X_sub_C i a)
  have degree_g (i : V) : degLex.degree (g i) = single i (S i).card := by
    rw [← degmap, hg, degree_prod_of_regular]
    · simp [Finset.sum_congr rfl (fun a _ => degLex.degree_X_sub_C i a)]
    · intro a _
      rw [degLex.monic_X_sub_C]
      exact isRegular_one
  obtain ⟨h, r, hfr, hdegree, hr⟩ := degLex.div (b := g)
    (fun i => by simp only [(monic i).leadingCoeff_eq_one, isUnit_one]) f
  have hr0 : r = 0 := by
    apply map_injective φ hi
    rw [map_zero]
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · intro i
      rw [degreeOf_eq_sup, support_map_of_injective _ hi, Finset.sup_lt_iff (by simp [hne i])]
      intro c hc
      rw [← not_le]
      intro hci
      apply hr c hc i
      rw [degree_g]
      exact Finsupp.single_le_iff.mpr hci
    · intro x hx
      have hsum : eval x (map φ (linearCombination (MvPolynomial V R) g h)) = 0 := by
        simp only [linearCombination_apply, Finsupp.sum, map_sum, smul_eq_mul, map_mul]
        apply Finset.sum_eq_zero
        intro i _
        rw [hg, eval_prod, Finset.prod_eq_zero (hx i) (by simp), mul_zero]
      have heq := congrArg (fun z => eval x (map φ z)) hfr
      change eval x (map φ f) = eval x (map φ (_ + r)) at heq
      rw [map_add, map_add, hsum, zero_add, hf x hx] at heq
      exact heq.symm
  refine ⟨h, by simpa [hr0] using hfr, ?_⟩
  intro i hh
  have hbound := degLex_totalDegree_monotone (hdegree i)
  rw [mul_comm, ← degree_degLexDegree,
    degree_mul_of_isRegular_right hh (by rw [(monic i).leadingCoeff_eq_one]; exact isRegular_one),
    degree_g, degree_add, degree_degLexDegree, degree_single] at hbound
  exact hbound

end MathPapers.Combinatorics.AlonFoundations
