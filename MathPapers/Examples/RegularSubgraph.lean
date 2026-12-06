import MathPapers.Combinatorics.RegularSubgraph

open MathPapers.Combinatorics.AlonGraph
open MvPolynomial

namespace MathPapers.Examples.RegularSubgraph

/-- n separately labelled edges joining the same pair of vertices. -/
def parallelEdges (n : ℕ) : LooplessMultigraph Bool (Fin n) where
  ends _ := Finset.univ
  card_ends _ := by decide

theorem parallel_edge_witness : IsRegularSubgraph (parallelEdges 3) 2 Finset.univ {0, 2} := by
  unfold IsRegularSubgraph
  decide

theorem prime_three_at_maximum :
    ∃ U S, IsRegularSubgraph (parallelEdges 5) 3 U S :=
  theorem_6_1 (by decide) _ (by rw [averageDegree, sum_degrees]; norm_num) (by decide)

/-- Six edges give a negative squarefree coefficient in odd characteristic. -/
theorem odd_characteristic_sign :
    coeff (edgeExponent Finset.univ) (graphPolynomial 3 (parallelEdges 6)) = -1 := by
  rw [graphPolynomial_coeff (p := 3) _ (by decide)]
  decide

theorem empty_selection_vanishes :
    eval (edgePoint (ZMod 2) (∅ : Finset (Fin 3))) (graphPolynomial 2 (parallelEdges 3)) = 0 := by
  by_contra h
  exact ((graphPolynomial_eval_ne_zero_iff _ _).mp h).1.ne_empty rfl

/-- At degree 2p, the modular test accepts a positive degree different from p. -/
theorem degree_cap_boundary :
    eval (edgePoint (ZMod 2) Finset.univ) (graphPolynomial 2 (parallelEdges 4)) ≠ 0 ∧
      degree (parallelEdges 4) Finset.univ false = 4 := by
  rw [graphPolynomial_eval_ne_zero_iff]
  decide

/-- Each side of the triangle occurs twice. The average is exactly 2p-2 for p=3. -/
def doubledTriangle : LooplessMultigraph (Fin 3) (Fin 6) where
  ends e := if e.val < 2 then {0, 1} else if e.val < 4 then {1, 2} else {0, 2}
  card_ends := by decide

theorem strict_average_boundary : averageDegree doubledTriangle = 4 ∧
    (∀ v, degree doubledTriangle Finset.univ v = 4) ∧
    ¬ ∃ U S, IsRegularSubgraph doubledTriangle 3 U S := by
  constructor
  · norm_num [averageDegree, sum_degrees]
  · unfold IsRegularSubgraph
    decide

/-- Two bundles of three parallel edges and an isolated fifth vertex. -/
def withIsolate : LooplessMultigraph (Fin 5) (Fin 6) where
  ends e := if e.val < 3 then {0, 1} else {2, 3}
  card_ends := by decide

theorem omits_isolated_vertex :
    ∃ U S, IsRegularSubgraph withIsolate 2 U S ∧ (4 : Fin 5) ∉ U := by
  obtain ⟨U, S, h⟩ := theorem_6_1 (p := 2) (by decide) withIsolate
    (by rw [averageDegree, sum_degrees]; norm_num) (by decide)
  refine ⟨U, S, h, ?_⟩
  rw [h.2.2.1]
  intro hv
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hv
  exact (show ∀ e, (4 : Fin 5) ∉ withIsolate.ends e by decide) e he

end MathPapers.Examples.RegularSubgraph
