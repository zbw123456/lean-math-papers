import MathPapers.Combinatorics.BKWSquareSixValue
import MathPapers.Combinatorics.BKWSquareSixLists
import MathPapers.Combinatorics.BKWLatinSixReduction
import MathPapers.Combinatorics.BKWSquareBadLists

/-! The integer graph coefficient and arbitrary list-colouring theorem follow
from the signed count with the second row fixed to the seven-cycle. -/
namespace MathPapers.Combinatorics.BKWSquareSixConditional

open BKWSquareSixPolynomial BKWLatinSixReduction BKWLatinSign BKWLatinBorder CompleteTotalLists

theorem coefficient_formula : polynomial.coeff target = 720 * (120 * ∑ r : Shifted, (sign r.val.val.val : ℤ)) := by
  rw [BKWSquareSixValue.coefficient_sum,signed_sum 6 (by decide),reduced_sum,shift_sum]
  norm_num [Nat.factorial]

theorem coefficient_of_count (count : (∑ r : Shifted, (sign r.val.val.val : ℤ))=2304) :
    polynomial.coeff target = 199065600 := by rw [coefficient_formula,count]; decide

theorem mixed_of_nonzero (nz : polynomial.coeff target≠0) :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 7 := by
  intro V E hv he
  obtain ⟨w⟩ := BKWSquareSixLists.local_lists nz _ _ _
    (fun i => (by decide : 6 ≤ 8).trans (hv (BKWCompleteBipartite.left 6 i)))
    (fun j => hv (BKWCompleteBipartite.right 6 j)) (fun i j => he (BKWCompleteBipartite.edge i j))
  exact to_totalLegal V E w

theorem sharp_budgets :
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 7 7 ∧
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 6 := by
  constructor
  · have h := BKWTheoremCCounterexamples.uniform_failure 6 (by decide)
    rwa [BKWCompleteBipartite.maximum] at h
  · exact BKWSquareBadLists.padded_failure (c:=2) (by change 3≤6; decide)

end MathPapers.Combinatorics.BKWSquareSixConditional
