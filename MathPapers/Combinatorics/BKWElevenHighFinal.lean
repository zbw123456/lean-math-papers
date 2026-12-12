import MathPapers.Combinatorics.BKWElevenSingleReduction
import MathPapers.Combinatorics.BKWElevenHighGrid10
import MathPapers.Combinatorics.BKWElevenHighGrid11
import MathPapers.Combinatorics.BKWElevenHighGrid12
import MathPapers.Combinatorics.BKWElevenHighGrid13
import MathPapers.Combinatorics.BKWElevenHighGrid14

/-! The last five maximal tables and the degree-four conclusion. -/
namespace MathPapers.Combinatorics.BKWElevenHighFinal
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenFourTables
set_option Elab.async false

theorem pending : BKWElevenSingleReduction.pending := by
  intro h lo
  have cases' : h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl
  · exact BKWElevenHighGrid10.lists
  · exact BKWElevenHighGrid11.lists
  · exact BKWElevenHighGrid12.lists
  · exact BKWElevenHighGrid13.lists
  · exact BKWElevenHighGrid14.lists

theorem mixed :
    ∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤11 →
      maxDegree G=4 → mixedChoosable G 6 5 :=
  BKWElevenSingleReduction.equivalence.mpr pending

end MathPapers.Combinatorics.BKWElevenHighFinal
