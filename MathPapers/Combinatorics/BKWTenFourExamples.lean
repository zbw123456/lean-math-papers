import MathPapers.Combinatorics.BKWTenFourShore

/-! Three sixteen-edge examples with zero, one and two full columns.
The order of endpoints alternates along the edge table. -/
namespace MathPapers.Combinatorics.BKWTenFourExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWFourShoreFive

def side (x : Fin 10) := decide (4 ≤ x.val)

def board0 : Multi 10 16 := ⟨#v[5, 0, 7, 0, 4, 1, 7, 1, 4, 2, 7, 2, 4, 3, 6, 3], #v[0, 6, 0, 9, 1, 6, 1, 9, 2, 5, 2, 8, 3, 5, 3, 8], by decide⟩

theorem profile0 : (fullColumns board0 side).card = 0 ∧ (BKWTwoHighShore.hard board0 side).card = 4 := by decide

theorem lists0 : mixedChoosable board0 6 5 :=
  BKWTenFourShore.narrow board0 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (board0.first.get e) ≠ side (board0.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide) (by decide)

def board1 : Multi 10 16 := ⟨#v[4, 0, 8, 0, 4, 1, 7, 1, 4, 2, 6, 2, 4, 3, 6, 3], #v[0, 6, 0, 9, 1, 5, 1, 9, 2, 5, 2, 8, 3, 5, 3, 7], by decide⟩

theorem profile1 : (fullColumns board1 side).card = 1 ∧ (BKWTwoHighShore.hard board1 side).card = 3 := by decide

theorem lists1 : mixedChoosable board1 6 5 :=
  BKWTenFourShore.narrow board1 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (board1.first.get e) ≠ side (board1.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide) (by decide)

def board2 : Multi 10 16 := ⟨#v[4, 0, 8, 0, 4, 1, 6, 1, 4, 2, 6, 2, 4, 3, 7, 3], #v[0, 5, 0, 9, 1, 5, 1, 9, 2, 5, 2, 7, 3, 5, 3, 8], by decide⟩

theorem profile2 : (fullColumns board2 side).card = 2 ∧ (BKWTwoHighShore.hard board2 side).card = 2 := by decide

theorem lists2 : mixedChoosable board2 6 5 :=
  BKWTenFourShore.narrow board2 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (board2.first.get e) ≠ side (board2.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide) (by decide)

end MathPapers.Combinatorics.BKWTenFourExamples
