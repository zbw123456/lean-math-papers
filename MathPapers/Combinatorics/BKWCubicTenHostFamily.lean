import MathPapers.Combinatorics.BKWCubicTenBounds
import MathPapers.Combinatorics.BKWCubicTenExceptions
import MathPapers.Combinatorics.BKWCubicTenBoardData

/-! Index the five host endpoint tables. The boolean incidence
matrix in every finite certificate agrees with its actual graph. -/
namespace MathPapers.Combinatorics.BKWCubicTenHostFamily
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSectionSevenQuestions

def edgeCount : Fin 5 → ℕ
  | ⟨0,_⟩ => 13
  | ⟨1,_⟩ => 14
  | ⟨2,_⟩ => 14
  | _ => 15

def graph : (h : Fin 5) → Multi 10 (edgeCount h)
  | ⟨0,_⟩ => BKWCubicTenExceptions.graph0
  | ⟨1,_⟩ => BKWCubicTenExceptions.graph1
  | ⟨2,_⟩ => BKWCubicTenExceptions.graph2
  | ⟨3,_⟩ => BKWCubicTenHosts.graph false
  | ⟨4,_⟩ => BKWCubicTenHosts.graph true

def place : Fin 5 ⊕ Fin 5 ≃ Fin 10 := finSumFinEquiv

theorem link : ∀ h i j : Fin 5, BKWCubicTenBoardData.target h i j=true →
    linked (graph h) (place (.inl i)) (place (.inr j)) := by decide

theorem lists (h : Fin 5) : mixedChoosable (graph h) 5 4 := by
  fin_cases h
  · exact BKWCubicTenExceptions.host0
  · exact BKWCubicTenExceptions.host1
  · exact BKWCubicTenExceptions.host2
  · exact BKWCubicTenBounds.mixed false
  · exact BKWCubicTenBounds.mixed true

end MathPapers.Combinatorics.BKWCubicTenHostFamily
