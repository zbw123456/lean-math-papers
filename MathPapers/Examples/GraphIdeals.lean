import MathPapers.Combinatorics.IndependentSetIdeal

open MathPapers.Combinatorics.AlonIndependentIdeal MathPapers.Combinatorics.AlonGraphIdeals
open MathPapers.Combinatorics.AlonGrid MvPolynomial

namespace MathPapers.Examples.GraphIdeals

/-- A five-cycle, numbered consecutively modulo five. -/
def pentagon : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm _ _ := Or.symm
  loopless := by
    change ∀ i : Fin 5, ¬ (i = i + 1 ∨ i = i + 1)
    decide

/-- The five-cycle has independence number two. Its polynomial belongs to the two-block ideal. -/
theorem pentagon_two_block_membership : graphPolynomial ℤ pentagon ∈ partitionIdeal 5 2 := by
  apply (theorem_9_1 pentagon).mp
  change ∀ T : Finset (Fin 5), 2 < T.card → ∃ i ∈ T, ∃ j ∈ T, j = i + 1 ∨ i = j + 1
  decide

/-- The five-cycle itself cannot be partitioned into two cliques. -/
theorem pentagon_has_no_two_clique_partition :
    ¬ ∃ b : Fin 5 → Fin 2, ∀ i j, (partitionGraph b).Adj i j → pentagon.Adj i j := by
  change ¬ ∃ b : Fin 5 → Fin 2, ∀ i j, (i ≠ j ∧ b i = b j) → j = i + 1 ∨ i = j + 1
  decide

/-- For a single edge the polynomial lies in the one-color ideal. -/
theorem one_color_edge (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    graphPolynomial K (⊤ : SimpleGraph (Fin 2)) ∈
      Ideal.span (Set.range fun i : Fin 2 => (X i ^ 1 - 1 : MvPolynomial (Fin 2) K)) := by
  apply (theorem_9_3 K _ (by decide : 0 < 1)).mp
  rintro ⟨c, hc⟩
  exact hc 0 1 (by decide) (Subsingleton.elim _ _)

/-- The empty layout has bandwidth zero, so no positive lower bound is certified. -/
theorem empty_layout_boundary :
    bandwidthPolynomial (⊥ : SimpleGraph (Fin 0)) 0 ∉ gridIdeal (fun _ => positionGrid 0) := by
  intro h
  have hpos := (proposition_9_4 _).mpr h
  have hzero : bandwidth (⊥ : SimpleGraph (Fin 0)) ≤ 0 :=
    (bandwidth_le_iff _).mpr ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  omega

end MathPapers.Examples.GraphIdeals
