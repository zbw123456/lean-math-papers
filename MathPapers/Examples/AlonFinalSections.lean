import MathPapers.Combinatorics.NullstellensatzFoundations
import MathPapers.Combinatorics.GraphWitnessSearch
import MathPapers.Combinatorics.CliqueColorIdeal
import MathPapers.Combinatorics.HypergraphIdeal
import MathPapers.Combinatorics.PrimeZeroSum

open MvPolynomial MathPapers.Combinatorics
open scoped BigOperators

namespace MathPapers.Examples.AlonFinalSections

/-- With five vertices, one of the two color classes always contains a triple. -/
theorem complete_triples_obstruction : AlonHypergraph.hyperPolynomial
    ((Finset.univ : Finset (Fin 5)).powersetCard 3) ∈
      Ideal.span (Set.range fun v : Fin 5 => (X v ^ 2 - 1 : MvPolynomial (Fin 5) ℚ)) := by
  apply (AlonHypergraph.proposition_9_5 _ (fun _ he => (Finset.mem_powersetCard.mp he).2)).mp
  unfold AlonHypergraph.TwoColorable
  decide

/-- One triple does admit a proper two-coloring. -/
theorem single_triple_separates : AlonHypergraph.hyperPolynomial
    ({Finset.univ} : Finset (Finset (Fin 3))) ∉
      Ideal.span (Set.range fun v : Fin 3 => (X v ^ 2 - 1 : MvPolynomial (Fin 3) ℚ)) := by
  intro h
  apply (AlonHypergraph.proposition_9_5 _ (fun e he => by
    rw [Finset.mem_singleton.mp he]; decide)).mpr h
  unfold AlonHypergraph.TwoColorable
  decide

/-- Two colors suffice for an edge, even over the field with two elements in 9.2. -/
theorem edge_two_color_characteristic_two :
    AlonGraphIdeals.graphPolynomial (ZMod 2) (⊤ : SimpleGraph (Fin 2)) ∉
      Ideal.span {p | ∃ S : Finset (Fin 2), S.card = 2+1 ∧
        p = AlonGraphIdeals.graphPolynomial (ZMod 2) (AlonCliqueColor.cliqueOn S)} := by
  intro h
  exact (AlonCliqueColor.theorem_9_2 (K := ZMod 2) _ 2).mpr h ⟨id, fun u _ hu => fun he =>
    (show u ≠ _ from hu) he⟩

/-- The prime-two Erdős–Ginzburg–Ziv result on three equal occurrences. -/
theorem repeated_positions : ∃ s : Finset (Fin 3), s.card = 2 ∧ ∑ _i ∈ s, (1 : ZMod 2) = 0 :=
  AlonZeroSum.proposition_8_2 (p := 2) (fun _ => 1)

/-- The empty product has a single candidate, even for an input type without a default. -/
theorem search_empty_grid :
    (AlonSearch.findWitness (R := Empty) (n := 0) Fin.elim0 (fun _ => true)).isSome := by
  decide

/-- The explicit search returns a witness at the far corner of a three-dimensional Boolean grid. -/
theorem search_boolean_corner :
    ((AlonSearch.findWitness (n := 3) (fun _ => [false,true])
      (fun x => x 0 && x 1 && x 2)).map (fun x => [x 0, x 1, x 2])) = some [true,true,true] := by
  decide

/-- Three parallel edges on two vertices; the first successful bit vector selects the last two. -/
def three_parallel : AlonGraph.LooplessMultigraph (Fin 2) (Fin 3) where
  ends _ := Finset.univ
  card_ends _ := by decide

theorem search_returns_regular_edges :
    AlonGraphSearch.findRegular three_parallel 2 = some {1,2} := by decide

/-- The shared three-color list yields an explicit coloring of the triangle. -/
theorem search_returns_triangle_colors :
    ((AlonGraphSearch.findColor (⊤ : SimpleGraph (Fin 3)) (fun _ => [0,1,2])).map
      (fun c => [c 0, c 1, c 2])) = some [0,1,2] := by decide

end MathPapers.Examples.AlonFinalSections
