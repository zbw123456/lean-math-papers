import MathPapers.Combinatorics.BKWThresholdFlexLeaf
import MathPapers.Combinatorics.BKWThresholdValentExamples

/-! Extending beyond strict slack, even when the greedy rule cannot start. -/
namespace MathPapers.Combinatorics.BKWThresholdFlexExamples
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  BKWThresholdValent BKWThresholdValentSlack BKWThresholdPressure BKWThresholdSharp
  BKWThresholdFlex BKWSectionSevenQuestions ERTCoreLists
variable {n m : ℕ}

theorem few (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 4)
    (one : ∀ x ∈ outside G 4, (nbr G (top G 4) x).card ≤ 1)
    (size : ∀ x ∈ top G 4, (component G (top G 4) x).card ≤ 5) : mixedChoosable G 6 4 :=
  (BKWThresholdFlexLeaf.quartic G bp cap one).mpr
    (BKWThresholdComponents.glue G _ fun x hx => BKWThresholdComponents.small G bp _ (size x hx))

theorem singleton (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 4) (low : (top G 4).card ≤ 1) :
    mixedChoosable G 6 4 :=
  few G bp cap (fun x _ => (card_le_card (filter_subset _ _)).trans low)
    (fun x hx => (card_le_card (component_spec G _ hx).2.1).trans (by omega))

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem strict_gain : ¬ BKWThresholdValentPeel.Peelable H 4 2 ∧ Flexible H 4 2 ∧
    mixedChoosable H 6 4 := by
  have cap : maxDegree H ≤ 4 := by rw [BKWThresholdSharp.size.1]; decide
  have empty : top H 4 = ∅ := by decide
  refine ⟨BKWThresholdValentExamples.tight,?_,singleton H sharp.1 cap (by rw [empty]; decide)⟩
  apply BKWThresholdFlexLeaf.limit H cap le_rfl
  intro x _
  simp [empty,nbr]

end MathPapers.Combinatorics.BKWThresholdFlexExamples
