import MathPapers.Combinatorics.BKWElevenEasyTwo

/-! Discharge the four maximal boards with two degree-two columns.
The other eleven remain explicit obligations. -/
namespace MathPapers.Combinatorics.BKWElevenEasyReduction
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenFourTables
open BKWElevenFourMaximal BKWElevenFourReduction BKWTenFourMaximal
set_option Elab.async false
set_option maxHeartbeats 1300000

def count (h : Fin 15) := (univ.filter (fun j => (col (board h) j).card=2)).card

theorem classes (h : Fin 15) : 2≤count h ↔ h=0 ∨ h=1 ∨ h=2 ∨ h=5 := by
  fin_cases h <;> decide

theorem easy (h : Fin 15) (low : 2≤count h) : mixedChoosable (table h) 6 5 := by
  rcases (classes h).mp low with rfl|rfl|rfl|rfl
  · exact BKWElevenEasyCycle.zero
  · exact BKWElevenEasyCycle.one
  · exact BKWElevenEasyTwo.two
  · exact BKWElevenEasyFold.five

def remaining := ∀ h, count h<2 → mixedChoosable (table h) 6 5

theorem split : obligations ↔ remaining := by
  refine ⟨fun ok h _ => ok h,?_⟩
  intro ok h
  rcases lt_or_ge (count h) 2 with lt|ge
  · exact ok h lt
  · exact easy h ge

theorem equivalence :
    (∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤11 →
      maxDegree G=4 → mixedChoosable G 6 5) ↔ remaining :=
  BKWElevenFourReduction.equivalence.trans split

end MathPapers.Combinatorics.BKWElevenEasyReduction
