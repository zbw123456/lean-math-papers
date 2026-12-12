import MathPapers.Combinatorics.BKWCrownLatinValue
import MathPapers.Combinatorics.BKWCrownSelection
import MathPapers.Combinatorics.BKWCrownEndpoints

/-! The exact top coefficient and the sharp uniform list total-chromatic number of
the five-crown, the complete bipartite graph on two shores of five minus the diagonal. -/
namespace MathPapers.Combinatorics.BKWCrown

open BKWCrownLatin BKWCrownGrid BKWCrownPolynomial BKWCut
  BKWSectionSevenQuestions BKWVertexGraph BKWSevenChoice BKWShannon

def graph : Multi 10 20 := BKWCrownEndpoints.graph

theorem link (i j : I) (ne : i ≠ j) : linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5))
    (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)) := BKWCrownEndpoints.link i j ne

theorem coefficient : poly.coeff target = 2880 := by
  rw [BKWCrownCoefficient.coefficient_by_sign,BKWCrownLatinValue.signed_count]
  decide

theorem lists : mixedChoosable graph 5 5 :=
  BKWCrownEndpoints.realize (BKWCrownSelection.select (coefficient ▸ (by decide : (2880 : ℤ) ≠ 0)))

theorem maximum : maxDegree graph = 4 := by decide

theorem list_number : IsLeast {k | totalChoosable graph k} 5 := by
  refine ⟨lists,fun k h => ?_⟩
  have lower := total_lower graph (show 0 < maxDegree graph by rw [maximum]; decide) h
  simpa only [maximum] using lower

end MathPapers.Combinatorics.BKWCrown
