import MathPapers.Combinatorics.BKWElevenTime
import MathPapers.Combinatorics.BKWElevenCubicWidth
import MathPapers.Combinatorics.BKWElevenFiveFinal
import MathPapers.Combinatorics.BKWElevenHighFinal

/-! The mixed budgets for all simple bipartite graphs of order at most eleven. -/
namespace MathPapers.Combinatorics.BKWElevenFinal
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm BKWCubicSearchTime
variable {n m : ℕ}

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G≤3
  · exact BKWElevenCubicWidth.eleven G hs s bp low ord
  by_cases four : maxDegree G=4
  · rw [four]
    exact BKWElevenHighFinal.mixed n m G hs s bp ord four
  by_cases five : maxDegree G=5
  · exact BKWElevenFiveFinal.mixed G hs s bp ord five
  exact BKWElevenLarge.high G hs s bp ord (by omega)

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := mixed G hs s bp ord V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤11)
    (V : Input n ℕ) (E : Input m ℕ) : (paint G V E).cost≤(1+inputLength V E*(3+41*(inputLength V E+2)))^42 :=
  BKWElevenTime.time G hs s bp ord V E

end MathPapers.Combinatorics.BKWElevenFinal
