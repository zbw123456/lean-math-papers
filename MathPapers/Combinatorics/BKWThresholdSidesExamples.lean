import MathPapers.Combinatorics.BKWThresholdSides
import MathPapers.Combinatorics.BKWThresholdHighExamples
import MathPapers.Combinatorics.BKWThresholdExamples

/-! The edge-first test saves a colour in graphs with few high vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdSidesExamples
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  BKWThresholdPressure BKWThresholdSparse BKWSectionSevenQuestions BKWThresholdHigh
  BKWThresholdHighExamples BKWThresholdExamples

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem squares_strong : mixedChoosable squares 5 3 := by
  have max : maxDegree squares = 3 := by decide
  have bp : Bip squares := by
    refine ⟨fun i => decide (i.val = 0 ∨ i.val = 3 ∨ i.val = 5),?_⟩
    unfold twoColor
    decide
  have h := BKWThresholdSides.four squares bp max.le (k := 2) (by decide)
    (by rw [high]; decide)
  rwa [max] at h

theorem parallel_strong : mixedChoosable bundle 6 4 := by
  have max : maxDegree bundle = 4 := by decide
  have bp : Bip bundle := by
    refine ⟨fun i => decide (i.val = 0),?_⟩
    unfold twoColor
    decide
  have g := BKWThresholdSides.four bundle bp max.le (k := 2) (by decide) (by decide)
  rwa [max] at g

end MathPapers.Combinatorics.BKWThresholdSidesExamples
