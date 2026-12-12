import MathPapers.Combinatorics.BKWElevenSingleGrid3
import MathPapers.Combinatorics.BKWElevenSingleGrid4
import MathPapers.Combinatorics.BKWElevenSingleGrid6
import MathPapers.Combinatorics.BKWElevenSingleGrid7
import MathPapers.Combinatorics.BKWElevenSingleGrid8
import MathPapers.Combinatorics.BKWElevenSingleGrid9

/-! Every remaining board with a degree-two column is discharged.
All indices at least ten are left as explicit obligations. -/
namespace MathPapers.Combinatorics.BKWElevenSingleReduction
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenFourTables
open BKWElevenEasyReduction (count remaining)
set_option maxHeartbeats 1300000
set_option Elab.async false

theorem classes (h : Fin 15) : count h=1 ↔ h=3 ∨ h=4 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 := by
  fin_cases h <;> decide

theorem high (h : Fin 15) : count h=0 ↔ 10≤h.val := by
  fin_cases h <;> decide

theorem single (h : Fin 15) (low : count h=1) : mixedChoosable (table h) 6 5 := by
  rcases (classes h).mp low with rfl|rfl|rfl|rfl|rfl|rfl
  · exact BKWElevenSingleGrid3.lists
  · exact BKWElevenSingleGrid4.lists
  · exact BKWElevenSingleGrid6.lists
  · exact BKWElevenSingleGrid7.lists
  · exact BKWElevenSingleGrid8.lists
  · exact BKWElevenSingleGrid9.lists

def pending := ∀ h : Fin 15, 10≤h.val → mixedChoosable (table h) 6 5

theorem split : remaining ↔ pending := by
  constructor
  · intro ok h bound
    exact ok h (by rw [(high h).mpr bound]; decide)
  · intro ok h lt
    by_cases zero : count h=0
    · exact ok h ((high h).mp zero)
    · exact single h (by omega)

theorem equivalence :
    (∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤11 →
      maxDegree G=4 → mixedChoosable G 6 5) ↔ pending :=
  BKWElevenEasyReduction.equivalence.trans split

end MathPapers.Combinatorics.BKWElevenSingleReduction
