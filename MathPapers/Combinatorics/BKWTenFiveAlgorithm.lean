import MathPapers.Combinatorics.BKWTenFiveReduction

/-! Exact list search outside the single possible exceptional family. -/
namespace MathPapers.Combinatorics.BKWTenFiveAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm BKWCubicSearchTime
open BKWTenFiveTransfer BKWTenFiveHosts BKWTenFiveReduction
variable {n m : ℕ}

def exceptional (G : Multi n m) (s : Fin n → Bool) :=
  n=10 ∧ maxDegree G=4 ∧ (shoreSet s false).card=5 ∧ (shoreSet s true).card=5 ∧ m≤19 ∧ embeds G host4

theorem outside (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (out : ¬exceptional G s) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_contra bad
  obtain ⟨a,b,c,d,e,f,_⟩ := necessary G hs s bp ord bad
  exact out ⟨a,b,c,d,e,f⟩

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (out : ¬exceptional G s) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := outside G hs s bp ord out V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤10)
    (V : Input n ℕ) (E : Input m ℕ) : (paint G V E).cost≤(1+inputLength V E*(3+35*(inputLength V E+2)))^36 :=
  BKWTenHighAlgorithm.time G hs s bp ord V E

end MathPapers.Combinatorics.BKWTenFiveAlgorithm
