import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Alon–Tarsi list coloring (Alon 1999, Theorem 7.2)

An edge label has a tail and a distinct head. Multiplicities are counted by
edge labels. The direction-normalized factor is X_tail - X_head.
-/

open MvPolynomial

namespace MathPapers.Combinatorics.AlonTarsi

variable {V E : Type*}

structure Orientation (V E : Type*) where
  tail : E → V
  head : E → V
  loopless : ∀ e, tail e ≠ head e

def underlying (D : Orientation V E) : SimpleGraph V where
  Adj u v := ∃ e, (D.tail e = u ∧ D.head e = v) ∨ (D.tail e = v ∧ D.head e = u)
  symm := by
    rintro u v ⟨e, h⟩
    exact ⟨e, h.symm⟩
  loopless := by
    rintro v ⟨e, h | h⟩ <;> exact D.loopless e (h.1.trans h.2.symm)

def endpointCount [DecidableEq V] (f : E → V) (S : Finset E) (v : V) : ℕ := (S.filter (fun e => f e = v)).card

noncomputable def exponentVector (f : E → V) (S : Finset E) : V →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single (f e) 1

theorem exponentVector_apply [DecidableEq V] (f : E → V) (S : Finset E) (v : V) :
    exponentVector f S v = endpointCount f S v := by
  simp [exponentVector, Finsupp.finset_sum_apply, Finsupp.single_apply, endpointCount]

theorem exponentVector_degree (f : E → V) (S : Finset E) : (exponentVector f S).degree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [exponentVector]
  | insert e S he ih =>
    rw [show exponentVector f (insert e S) = Finsupp.single (f e) 1 + exponentVector f S by
      simp [exponentVector, he], Finsupp.degree_add, Finsupp.degree_single, ih, Finset.card_insert_of_not_mem he,
      add_comm]

theorem product_variables (f : E → V) (S : Finset E) :
    (∏ e ∈ S, X (f e) : MvPolynomial V ℤ) = monomial (exponentVector f S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [exponentVector, monomial_zero']
  | insert e S he ih =>
    rw [Finset.prod_insert he, ih, X, monomial_mul]
    simp [exponentVector, he]

variable [Fintype E]

noncomputable def orientationPolynomial (D : Orientation V E) : MvPolynomial V ℤ :=
  ∏ e, (X (D.tail e) - X (D.head e))

/-- Choosing the head term on S flips exactly those edge directions. -/
theorem orientation_expansion [DecidableEq E] (D : Orientation V E) :
    orientationPolynomial D = ∑ S : Finset E,
      monomial (exponentVector D.head S + exponentVector D.tail Sᶜ) ((-1 : ℤ) ^ S.card) := by
  have h := Fintype.prod_add (fun e => -X (D.head e) : E → MvPolynomial V ℤ) (fun e => X (D.tail e))
  rw [orientationPolynomial, show (∏ e, (X (D.tail e) - X (D.head e)) : MvPolynomial V ℤ) =
    ∏ e, (-X (D.head e) + X (D.tail e)) by simp only [sub_eq_add_neg, add_comm], h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg, product_variables, product_variables, mul_assoc, monomial_mul, one_mul]
  rw [show (-1 : MvPolynomial V ℤ) ^ S.card = C ((-1 : ℤ) ^ S.card) by simp, C_mul_monomial, mul_one]

/-- Spanning edge subsets, allowing isolated vertices and the empty subgraph. -/
def eulerianSubsets [Fintype V] [DecidableEq V] (D : Orientation V E) : Finset (Finset E) :=
  Finset.univ.filter fun S => ∀ v, endpointCount D.head S v = endpointCount D.tail S v

def evenCount [Fintype V] [DecidableEq V] (D : Orientation V E) : ℕ :=
  ((eulerianSubsets D).filter fun S => Even S.card).card

def oddCount [Fintype V] [DecidableEq V] (D : Orientation V E) : ℕ :=
  ((eulerianSubsets D).filter fun S => Odd S.card).card

theorem flipped_exponent_eq_iff [Fintype V] [DecidableEq V] [DecidableEq E] (D : Orientation V E) (S : Finset E) :
    exponentVector D.head S + exponentVector D.tail Sᶜ = exponentVector D.tail Finset.univ ↔
      S ∈ eulerianSubsets D := by
  have split : exponentVector D.tail S + exponentVector D.tail Sᶜ = exponentVector D.tail Finset.univ :=
    Finset.sum_add_sum_compl S _
  rw [← split, add_left_inj]
  simp only [eulerianSubsets, Finset.mem_filter, Finset.mem_univ, true_and, DFunLike.ext_iff,
    exponentVector_apply]

theorem eulerian_sign_sum [Fintype V] [DecidableEq V] (D : Orientation V E) :
    (∑ S ∈ eulerianSubsets D, (-1 : ℤ) ^ S.card) = (evenCount D : ℤ) - oddCount D := by
  rw [evenCount, oddCount, Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : Even S.card
  · simp [h.neg_one_pow, h, ← Nat.not_even_iff_odd]
  · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow, h, ← Nat.not_even_iff_odd]

theorem orientation_coefficient [Fintype V] [DecidableEq V] [DecidableEq E] (D : Orientation V E) :
    coeff (exponentVector D.tail Finset.univ) (orientationPolynomial D) =
      (evenCount D : ℤ) - oddCount D := by
  rw [orientation_expansion, coeff_sum, ← eulerian_sign_sum]
  simp only [coeff_monomial, flipped_exponent_eq_iff]
  rw [← Finset.sum_filter]
  simp

/-- The paper orders the two variables in each factor by their vertex labels. -/
noncomputable def orderedPolynomial [LinearOrder V] (D : Orientation V E) : MvPolynomial V ℤ :=
  ∏ e, if D.head e < D.tail e then X (D.head e) - X (D.tail e) else X (D.tail e) - X (D.head e)

theorem ordered_polynomial_sign [LinearOrder V] (D : Orientation V E) :
    orderedPolynomial D = C ((-1 : ℤ) ^ (Finset.univ.filter fun e => D.head e < D.tail e).card) *
      orientationPolynomial D := by
  unfold orderedPolynomial orientationPolynomial
  calc
    _ = ∏ e, (if D.head e < D.tail e then (-1 : MvPolynomial V ℤ) else 1) *
        (X (D.tail e) - X (D.head e)) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h : D.head e < D.tail e <;> simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite]; simp

theorem ordered_coefficient [Fintype V] [LinearOrder V] [DecidableEq E] (D : Orientation V E) :
    coeff (exponentVector D.tail Finset.univ) (orderedPolynomial D) =
      (-1 : ℤ) ^ (Finset.univ.filter fun e => D.head e < D.tail e).card *
        ((evenCount D : ℤ) - oddCount D) := by
  rw [ordered_polynomial_sign, coeff_C_mul, orientation_coefficient]

theorem eval_ne_zero_iff (D : Orientation V E) (c : V → ℤ) :
    eval c (orientationPolynomial D) ≠ 0 ↔ ∀ u v, (underlying D).Adj u v → c u ≠ c v := by
  simp only [orientationPolynomial, eval_prod, map_sub, eval_X, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies, sub_ne_zero]
  constructor
  · rintro h u v ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h e
    · exact (h e).symm
  · intro h e
    exact h _ _ ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem orientation_degree_le (D : Orientation V E) :
    (orientationPolynomial D).totalDegree ≤ Fintype.card E := by
  calc
    _ ≤ ∑ e, (X (D.tail e) - X (D.head e) : MvPolynomial V ℤ).totalDegree :=
      totalDegree_finset_prod _ _
    _ ≤ ∑ _ : E, 1 := Finset.sum_le_sum fun e _ => (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    _ = _ := by simp

/-- Lists may be larger than the outdegree-plus-one threshold. -/
theorem list_coloring [Fintype V] [DecidableEq V] [DecidableEq E] (D : Orientation V E) (hparity : evenCount D ≠ oddCount D)
    (L : V → Finset ℤ) (hsize : ∀ v, endpointCount D.tail Finset.univ v < (L v).card) :
    ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ ∀ u v, (underlying D).Adj u v → c u ≠ c v := by
  have hc : coeff (exponentVector D.tail Finset.univ) (orientationPolynomial D) ≠ 0 := by
    rw [orientation_coefficient, sub_ne_zero]
    exact_mod_cast hparity
  have hd : (orientationPolynomial D).totalDegree = (exponentVector D.tail Finset.univ).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change _ ≤ (exponentVector D.tail Finset.univ).degree
    rw [exponentVector_degree, Finset.card_univ]
    exact orientation_degree_le D
  obtain ⟨c, hcL, he⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd L
    (fun v => by simpa [exponentVector_apply] using hsize v)
  exact ⟨c, hcL, (eval_ne_zero_iff D c).mp he⟩

/-- Alon (1999), Theorem 7.2, with integer lists of exactly the specified sizes. -/
theorem theorem_7_2 [Fintype V] [DecidableEq V] [DecidableEq E] (D : Orientation V E) (hparity : evenCount D ≠ oddCount D)
    (L : V → Finset ℤ) (hsize : ∀ v, (L v).card = endpointCount D.tail Finset.univ v + 1) :
    ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ ∀ u v, (underlying D).Adj u v → c u ≠ c v := by
  exact list_coloring D hparity L (fun v => (hsize v) ▸ Nat.lt_succ_self _)

end MathPapers.Combinatorics.AlonTarsi
