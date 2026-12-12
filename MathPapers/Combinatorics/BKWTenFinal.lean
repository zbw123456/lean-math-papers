import MathPapers.Combinatorics.BKWTenFiveAlgorithm
import MathPapers.Combinatorics.BKWHostFour

/-! The mixed budgets for all simple bipartite graphs of order at most ten. -/
namespace MathPapers.Combinatorics.BKWTenFinal
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm BKWCubicSearchTime
variable {n m : ℕ}

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  BKWTenFiveReduction.equivalence.mpr BKWHostFour.lists4 n m G hs s bp ord

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := mixed G hs s bp ord V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤10)
    (V : Input n ℕ) (E : Input m ℕ) : (paint G V E).cost≤(1+inputLength V E*(3+35*(inputLength V E+2)))^36 :=
  BKWTenHighAlgorithm.time G hs s bp ord V E

end MathPapers.Combinatorics.BKWTenFinal
