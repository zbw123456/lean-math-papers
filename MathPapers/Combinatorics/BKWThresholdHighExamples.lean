import MathPapers.Combinatorics.BKWThresholdDense

/-! The three restoration phases on two squares sharing an edge. -/
namespace MathPapers.Combinatorics.BKWThresholdHighExamples
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWThresholdCross
  BKWCoreInduced BKWSectionSevenQuestions BKWThresholdDrop BKWThresholdHigh

def squares : Multi 6 7 := ⟨#v[0,0,2,3,0,4,5],#v[1,2,3,1,4,5,1],by decide⟩
def keep : Nodes 6 := {0,1}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem high : highSet squares 2 = keep := by decide
example : (rows squares keep).card = 1 := by decide
example : (cross squares keep).card = 4 := by decide
example : (afterRows squares keep).card = 5 := by decide
example : ¬ BKWThresholdCut.Condition squares 3 keep := by unfold BKWThresholdCut.Condition; decide

theorem mixed : mixedChoosable squares 5 4 := by
  apply high_graph squares (D := 3) (k := 2) (by decide) (by decide) (by decide)
  · rw [high]
    decide
  · rw [high]
    refine ⟨fun i => decide (i.val = 0),?_⟩
    unfold twoColor
    decide

theorem triangle : mixedChoosable JMSWalkExamples.triangle 5 4 := by
  apply high_graph JMSWalkExamples.triangle (D := 3) (k := 2) (by decide) (by decide) (by decide)
  · decide
  · refine ⟨fun _ => false,?_⟩
    unfold twoColor
    decide

end MathPapers.Combinatorics.BKWThresholdHighExamples
