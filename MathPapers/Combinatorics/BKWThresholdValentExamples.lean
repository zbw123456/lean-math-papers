import MathPapers.Combinatorics.BKWThresholdValentSlack

/-! A strict point can unlock a tight vertex. Failure of peeling is not failure of colouring. -/
namespace MathPapers.Combinatorics.BKWThresholdValentExamples
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  ERTCoreLists BKWSectionSevenQuestions BKWThresholdPressure
  BKWThresholdValent BKWThresholdValentPeel BKWThresholdValentSlack BKWThresholdSharp

def tree : Multi 7 6 := ⟨#v[0,0,0,0,1,1],#v[1,2,3,4,5,6],by decide⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

example : 1 ∉ top tree 4 ∧ weight tree univ 1 = 6 := by decide

theorem peel_tree : Peelable tree 4 2 :=
  (iff_slack tree (by decide : maxDegree tree ≤ 4) le_rfl).mpr (by unfold Slack; decide)

theorem mixed_tree : mixedChoosable tree 6 4 := by
  have bp : Bip tree := by
    refine ⟨fun i => decide (i.val = 0 ∨ 5 ≤ i.val),?_⟩
    unfold twoColor
    decide
  exact (iff_choose tree bp (by decide) peel_tree).mpr
    (BKWThresholdComponents.small tree bp _ (by decide))

theorem tight : ¬ Peelable H 4 2 := by
  intro peel
  obtain ⟨y,_,h⟩ := required H peel 0 (by decide)
  have eq : ∀ i, weight H univ i = 6 := by decide
  rw [eq] at h
  omega

theorem still_possible : mixedChoosable H 6 4 :=
  BKWCoreReduction.monotone_lists H BKWThreeThree.conjecture_C_three_three (by decide) le_rfl

end MathPapers.Combinatorics.BKWThresholdValentExamples
