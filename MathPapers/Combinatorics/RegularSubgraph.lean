import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-! # Alon's polynomial proof of the regular subgraph theorem
Each edge has its own label and two distinct endpoints. Selecting a set of labels
retains their endpoints and counts parallel edges with their original multiplicities.
-/

open MvPolynomial
open scoped BigOperators

namespace MathPapers.Combinatorics.AlonGraph

structure LooplessMultigraph (V E : Type*) where
  ends : E → Finset V
  card_ends : ∀ e, (ends e).card = 2

variable {V E : Type*}

/-- The degree at a vertex after retaining precisely the edges in S. -/
def degree [DecidableEq V] (G : LooplessMultigraph V E) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => v ∈ G.ends e).card

def averageDegree [Fintype V] [Fintype E] [DecidableEq V] (G : LooplessMultigraph V E) : ℚ :=
  (∑ v, degree G Finset.univ v : ℕ) / (Fintype.card V : ℚ)

/-- U contains precisely the endpoints of S, so vertices outside U are discarded. -/
def IsRegularSubgraph [DecidableEq V] (G : LooplessMultigraph V E) (p : ℕ)
    (U : Finset V) (S : Finset E) : Prop :=
  S.Nonempty ∧ U.Nonempty ∧ U = S.biUnion G.ends ∧ ∀ v ∈ U, degree G S v = p

theorem sum_degrees [Fintype V] [DecidableEq V] (G : LooplessMultigraph V E) (S : Finset E) :
    ∑ v, degree G S v = 2 * S.card := by
  classical
  calc
    _ = ∑ v : V, ∑ e ∈ S, if v ∈ G.ends e then 1 else 0 := by simp [degree]
    _ = ∑ e ∈ S, ∑ v : V, if v ∈ G.ends e then 1 else 0 := Finset.sum_comm
    _ = 2 * S.card := by simp [G.card_ends, Nat.mul_comm]

theorem edge_count_of_average [Fintype V] [Fintype E] [DecidableEq V]
    {p : ℕ} (hp : p.Prime) (G : LooplessMultigraph V E)
    (h : 2 * (p : ℚ) - 2 < averageDegree G) :
    (p - 1) * Fintype.card V < Fintype.card E := by
  rw [averageDegree, sum_degrees, Finset.card_univ] at h
  by_cases hV : Fintype.card V = 0
  · simp [hV] at h
    exact (hp.ne_zero h).elim
  have hv : (0 : ℚ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hV
  have h' := (lt_div_iff₀ hv).mp h
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hr : ((p - 1 : ℕ) : ℚ) * Fintype.card V < Fintype.card E := by
    push_cast at h'
    rw [hcast]
    linarith
  exact_mod_cast hr

/-- The exponents of the squarefree monomial with variable set S. -/
noncomputable def edgeExponent (S : Finset E) : E →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 1

theorem edgeExponent_degree (S : Finset E) : (edgeExponent S).degree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [edgeExponent]
  | insert e S he ih =>
    rw [show edgeExponent (insert e S) = Finsupp.single e 1 + edgeExponent S by simp [edgeExponent, he],
      Finsupp.degree_add, Finsupp.degree_single, ih, Finset.card_insert_of_not_mem he, add_comm]

theorem edgeExponent_univ_apply [Fintype E] (e : E) : edgeExponent Finset.univ e = 1 := by
  classical
  simp [edgeExponent, Finsupp.finset_sum_apply, Finsupp.single_apply]

/-- This product is the indicator of the origin on the Boolean grid. -/
noncomputable def originProduct (R : Type*) [CommRing R] (S : Finset E) : MvPolynomial E R :=
  ∏ e ∈ S, (1 - X e)

theorem originProduct_degree_le {R : Type*} [CommRing R] [Nontrivial R] (S : Finset E) :
    (originProduct R S).totalDegree ≤ S.card := by
  calc
    _ ≤ ∑ e ∈ S, (1 - X e : MvPolynomial E R).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ _e ∈ S, 1 := Finset.sum_le_sum fun e _ =>
      (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    _ = _ := by simp

theorem originProduct_coeff {R : Type*} [CommRing R] [Nontrivial R] (S : Finset E) :
    coeff (edgeExponent S) (originProduct R S) = (-1 : R) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [edgeExponent, originProduct]
  | insert e S he ih =>
    have hz : coeff (edgeExponent (insert e S)) (originProduct R S) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change _ < (edgeExponent (insert e S)).degree
      rw [edgeExponent_degree, Finset.card_insert_of_not_mem he]
      exact Nat.lt_succ_of_le (originProduct_degree_le S)
    have hprod : originProduct R (insert e S) = (1 - X e) * originProduct R S := by
      simp [originProduct, he]
    have hexp : edgeExponent (insert e S) = Finsupp.single e 1 + edgeExponent S := by
      simp [edgeExponent, he]
    rw [hprod, sub_mul, one_mul, coeff_sub, hz, hexp, coeff_X_mul, ih,
      Finset.card_insert_of_not_mem he, pow_succ, mul_neg, mul_one, zero_sub]

variable [Fintype E] [DecidableEq V]

noncomputable def incidenceForm (R : Type*) [CommRing R] (G : LooplessMultigraph V E)
    (v : V) : MvPolynomial E R :=
  ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), X e

theorem incidenceForm_degree_le {R : Type*} [CommRing R] [Nontrivial R]
    (G : LooplessMultigraph V E) (v : V) : (incidenceForm R G v).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun e _ => (totalDegree_X e).le

variable [Fintype V]

noncomputable def vertexProduct (p : ℕ) (G : LooplessMultigraph V E) : MvPolynomial E (ZMod p) :=
  ∏ v, (1 - incidenceForm (ZMod p) G v ^ (p - 1))

noncomputable def graphPolynomial (p : ℕ) (G : LooplessMultigraph V E) : MvPolynomial E (ZMod p) :=
  vertexProduct p G - originProduct (ZMod p) Finset.univ

theorem vertexProduct_degree_le {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E) :
    (vertexProduct p G).totalDegree ≤ (p - 1) * Fintype.card V := by
  calc
    _ ≤ ∑ v, (1 - incidenceForm (ZMod p) G v ^ (p - 1)).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ _v : V, (p - 1) := by
      refine Finset.sum_le_sum fun v _ => (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp
      · exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (incidenceForm_degree_le G v)).trans_eq
          (Nat.mul_one _))
    _ = _ := by simp [Nat.mul_comm]

theorem graphPolynomial_coeff {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E)
    (h : (p - 1) * Fintype.card V < Fintype.card E) :
    coeff (edgeExponent Finset.univ) (graphPolynomial p G) = (-1 : ZMod p) ^ (Fintype.card E + 1) := by
  have hz : coeff (edgeExponent (Finset.univ : Finset E)) (vertexProduct p G) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change _ < (edgeExponent (Finset.univ : Finset E)).degree
    rw [edgeExponent_degree, Finset.card_univ]
    exact (vertexProduct_degree_le G).trans_lt h
  rw [graphPolynomial, coeff_sub, hz, originProduct_coeff, Finset.card_univ, pow_succ]
  simp

theorem boolean_nonzero {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E)
    (h : (p - 1) * Fintype.card V < Fintype.card E) :
    ∃ x : E → ZMod p, (∀ e, x e ∈ ({0, 1} : Finset (ZMod p))) ∧ eval x (graphPolynomial p G) ≠ 0 := by
  have hc : coeff (edgeExponent Finset.univ) (graphPolynomial p G) ≠ 0 := by
    rw [graphPolynomial_coeff G h]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hd : (graphPolynomial p G).totalDegree = (edgeExponent (Finset.univ : Finset E)).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change _ ≤ (edgeExponent (Finset.univ : Finset E)).degree
    rw [edgeExponent_degree, Finset.card_univ]
    exact (totalDegree_sub _ _).trans (max_le ((vertexProduct_degree_le G).trans h.le)
      (originProduct_degree_le Finset.univ))
  apply combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd
  intro e
  simp [edgeExponent_univ_apply, zero_ne_one]

variable [DecidableEq E]

def edgePoint (R : Type*) [Zero R] [One R] (S : Finset E) (e : E) : R :=
  if e ∈ S then 1 else 0

theorem boolean_point_is_edgePoint {p : ℕ} [Fact p.Prime] (x : E → ZMod p)
    (hx : ∀ e, x e ∈ ({0, 1} : Finset (ZMod p))) :
    ∃ S : Finset E, x = edgePoint (ZMod p) S := by
  refine ⟨Finset.univ.filter (fun e => x e = 1), ?_⟩
  funext e
  rcases Finset.mem_insert.mp (hx e) with h | h
  · simp [edgePoint, h, zero_ne_one]
  · simp [edgePoint, Finset.mem_singleton.mp h]

omit [Fintype V] in
theorem incidenceForm_eval {p : ℕ} (G : LooplessMultigraph V E) (S : Finset E) (v : V) :
    eval (edgePoint (ZMod p) S) (incidenceForm (ZMod p) G v) = (degree G S v : ZMod p) := by
  have he : (Finset.univ.filter fun e => v ∈ G.ends e).filter (fun e => e ∈ S) =
      S.filter (fun e => v ∈ G.ends e) := by ext; simp [and_comm]
  simp only [incidenceForm, eval_sum, eval_X, edgePoint, Finset.sum_boole, he, degree]

omit [Fintype V] in
theorem vertexFactor_eval {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E) (S : Finset E) (v : V) :
    eval (edgePoint (ZMod p) S) (1 - incidenceForm (ZMod p) G v ^ (p - 1)) =
      if p ∣ degree G S v then 1 else 0 := by
  rw [map_sub, map_one, map_pow, incidenceForm_eval, ZMod.pow_card_sub_one]
  by_cases hd : p ∣ degree G S v
  · simp [hd, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd]
  · simp [hd, mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hd]

theorem originProduct_eval {R : Type*} [CommRing R] (S : Finset E) :
    eval (edgePoint R S) (originProduct R Finset.univ) = if S = ∅ then 1 else 0 := by
  rw [originProduct, eval_prod]
  by_cases h : S = ∅
  · subst S
    simp [edgePoint]
  · rw [if_neg h]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [edgePoint, he])

/-- Exact nonvanishing criterion, including cancellation at the all-zero point. -/
theorem graphPolynomial_eval_ne_zero_iff {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E)
    (S : Finset E) : eval (edgePoint (ZMod p) S) (graphPolynomial p G) ≠ 0 ↔
      S.Nonempty ∧ ∀ v, p ∣ degree G S v := by
  rw [graphPolynomial, map_sub, originProduct_eval, vertexProduct, eval_prod]
  simp_rw [vertexFactor_eval]
  by_cases hs : S = ∅
  · subst S
    simp [degree]
  · simp [hs, Finset.nonempty_iff_ne_empty, Finset.prod_ne_zero_iff]

omit [DecidableEq E] in
theorem exists_divisible_selection {p : ℕ} [Fact p.Prime] (G : LooplessMultigraph V E)
    (h : (p - 1) * Fintype.card V < Fintype.card E) :
    ∃ S : Finset E, S.Nonempty ∧ ∀ v, p ∣ degree G S v := by
  classical
  obtain ⟨x, hx, hF⟩ := boolean_nonzero G h
  obtain ⟨S, rfl⟩ := boolean_point_is_edgePoint x hx
  exact ⟨S, (graphPolynomial_eval_ne_zero_iff G S).mp hF⟩

omit [Fintype V] [DecidableEq E] in
theorem regular_on_endpoints {p : ℕ} (G : LooplessMultigraph V E) (S : Finset E) (hs : S.Nonempty)
    (hdiv : ∀ v, p ∣ degree G S v) (hmax : ∀ v, degree G Finset.univ v < 2 * p) :
    IsRegularSubgraph G p (S.biUnion G.ends) S := by
  obtain ⟨e, he⟩ := hs
  have hends : (G.ends e).Nonempty := Finset.card_pos.mp (by rw [G.card_ends]; decide)
  refine ⟨⟨e, he⟩, Finset.biUnion_nonempty.mpr ⟨e, he, hends⟩, rfl, ?_⟩
  intro v hv
  obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
  have hpos : 0 < degree G S v := Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩⟩
  have hle : degree G S v ≤ degree G Finset.univ v :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  exact Nat.eq_of_dvd_of_lt_two_mul hpos.ne' (hdiv v) (hle.trans_lt (hmax v))

omit [DecidableEq E] in
/-- Alon (1999), Theorem 6.1. The subgraph uses the selected edge labels and their endpoints. -/
theorem theorem_6_1 {p : ℕ} (hp : p.Prime) (G : LooplessMultigraph V E)
    (havg : 2 * (p : ℚ) - 2 < averageDegree G)
    (hmax : ∀ v, degree G Finset.univ v ≤ 2 * p - 1) :
    ∃ U : Finset V, ∃ S : Finset E, IsRegularSubgraph G p U S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hs, hd⟩ := exists_divisible_selection G (edge_count_of_average hp G havg)
  have hp' := hp.pos
  exact ⟨_, S, regular_on_endpoints G S hs hd (fun v => by have := hmax v; omega)⟩

end MathPapers.Combinatorics.AlonGraph
