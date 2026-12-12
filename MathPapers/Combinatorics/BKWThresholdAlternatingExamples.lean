import MathPapers.Combinatorics.BKWThresholdAlternating

/-! The mixed one-at-a-time kernel is full on K₂,₃ but its low shore restores together. -/
namespace MathPapers.Combinatorics.BKWThresholdAlternatingExamples
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWThresholdCut
  BKWCoreInduced BKWSectionSevenQuestions BKWThresholdDrop BKWThresholdMinimal
  BKWThresholdAlternating BKWThresholdKernel BKWThresholdStable

def rectangle : Multi 5 6 := ⟨#v[0,0,0,1,1,1],#v[2,3,4,2,3,4],by decide⟩
def keep : Nodes 5 := {0,1}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem stable : Fixed rectangle 3 := by
  have eq : kernel rectangle 5 4 = univ := by decide
  have h := (greatest rectangle 5 4).1
  rw [eq] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem shore : Shore rectangle keep 2 := by
  unfold Shore
  decide

theorem not_avoided : ¬ Avoid rectangle 3 := by
  intro av
  exact alternating_two rectangle (by decide) av (by decide) (by decide : keep ≠ univ) shore

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem mixed : mixedChoosable rectangle 5 4 := by
  apply BKWThresholdAlternating.drop rectangle (D := 3) (by decide)
    (condition rectangle (by decide) (by decide) shore)
  · refine ⟨fun _ => false,?_⟩
    unfold twoColor
    decide
  · decide

end MathPapers.Combinatorics.BKWThresholdAlternatingExamples
