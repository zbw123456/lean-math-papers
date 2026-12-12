import MathPapers.Combinatorics.BKWCubicTen

/-! The subdivision of K4 has an unbalanced ten-vertex core. A second
example runs the endpoint solver on a nonregular maximal board. -/
namespace MathPapers.Combinatorics.BKWCubicTenExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWCubicAlgorithm
open BKWSectionSevenQuestions BKWCubicTenAlgorithms

def subdivided : Multi 10 12 :=
  ⟨#v[0,1,0,2,0,3,1,2,1,3,2,3],#v[4,4,5,5,6,6,7,7,8,8,9,9],by decide⟩

theorem three_colour_edge_lists : mixedChoosable subdivided 5 3 := by
  apply BKWCubicTenShores.imbalanced subdivided (fun x => decide (4≤x.val))
  · unfold twoColor
    decide
  · decide
  · decide
  · decide

def colors : Vector ℕ 10 × Vector ℕ 14 := (#v[0,0,2,1,1,1,2,2,0,0],#v[2,1,3,4,1,0,1,3,0,3,2,3,2,4])

def inputs := (preferred 5 colors.1,preferred 4 colors.2)

theorem legal : totalLegal BKWCubicTenExceptions.graph1 inputs.1 inputs.2 colors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

#guard solve BKWCubicTenExceptions.graph1 inputs.1 inputs.2 == some colors

end MathPapers.Combinatorics.BKWCubicTenExamples
