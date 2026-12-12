import MathPapers.Combinatorics.BKWCubicTenCore
import MathPapers.Combinatorics.BKWCubicTenBoardCase0
import MathPapers.Combinatorics.BKWCubicTenBoardCase1
import MathPapers.Combinatorics.BKWCubicTenBoardCase2

/-! BKW Conjecture C for every simple bipartite graph of maximum
degree at most three on at most ten vertices. -/
namespace MathPapers.Combinatorics.BKWCubicTen
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction BKWCoreInduced
open BKWCubicAlgorithm BKWCubicTenBoardCover
variable {n m : ℕ}

theorem checked : Checked := by
  intro h i
  fin_cases h
  · exact BKWCubicTenBoardCase0.verified i
  · exact BKWCubicTenBoardCase1.verified i
  · exact BKWCubicTenBoardCase2.verified i

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤10) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  BKWCubicTenCore.mixed checked G hs s bp cap ord

theorem core_components (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (each : ∀ x, BKWCubicTenCore.small (BKWCoreTransfer.graph G) x) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  BKWCubicTenCore.core_components checked G hs s bp each

theorem necessary_component (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    ∃ x, let K := BKWCoreTransfer.graph G
         let C := component K univ x
         9<size C ∧ (10<size C ∨ 3<maxDegree (induced K C)) :=
  BKWCubicTenCore.necessary checked G hs s bp bad

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤10) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ i, maxDegree G+1≤(E.get i).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := mixed G hs s bp cap ord V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (cap : maxDegree G≤3) (ord : n≤10) (V : Input n ℕ) (E : Input m ℕ) :
    (paint G V E).cost ≤ (1+inputLength V E*(3+25*(inputLength V E+2)))^26 :=
  BKWCubicTenAlgorithms.time_for_slots _ _ _ (BKWCubicTenCore.slot_bound G cap ord)

end MathPapers.Combinatorics.BKWCubicTen
