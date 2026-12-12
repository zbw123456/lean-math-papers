import MathPapers.Combinatorics.BKWTenFivePeel

/-! The four low-degree boards and the remaining nineteen-edge board.
Rows and columns are numbered with a deficient centre first. -/
namespace MathPapers.Combinatorics.BKWTenFiveHosts
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSectionSevenQuestions BKWRectangleSubgraphs

def side (x : Fin 10) := decide (5 ≤ x.val)

def host0 : Multi 10 17 := ⟨#v[0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9], by decide⟩

theorem lists0 : mixedChoosable host0 6 5 :=
  BKWTenFivePeel.peel host0 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (host0.first.get e) ≠ side (host0.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide)
    (univ.erase 0) (by decide) [.inr 0, .inl 0] (by decide)

def host1 : Multi 10 18 := ⟨#v[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 8, 6, 7, 8, 9, 6, 7, 8, 9, 5, 6, 7, 9, 6, 7, 8, 9], by decide⟩

theorem lists1 : mixedChoosable host1 6 5 :=
  BKWTenFivePeel.peel host1 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (host1.first.get e) ≠ side (host1.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide)
    (univ.erase 0) (by decide) [.inr 1, .inr 0, .inl 0] (by decide)

def host2 : Multi 10 18 := ⟨#v[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9, 5, 6, 7, 6, 7, 8, 9], by decide⟩

theorem lists2 : mixedChoosable host2 6 5 :=
  BKWTenFivePeel.peel host2 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (host2.first.get e) ≠ side (host2.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide)
    (univ.erase 5) (by decide) [.inr 11, .inr 0, .inl 5] (by decide)

def host3 : Multi 10 18 := ⟨#v[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 8, 6, 7, 8, 9, 6, 7, 8, 9, 5, 6, 7, 9, 5, 6, 7, 9], by decide⟩

theorem lists3 : mixedChoosable host3 6 5 :=
  BKWTenFivePeel.peel host3 (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (host3.first.get e) ≠ side (host3.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide)
    (univ.erase 0) (by decide) [.inr 1, .inr 0, .inl 0] (by decide)

def host4 : Multi 10 19 := ⟨#v[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9, 5, 6, 7, 9, 5, 6, 7, 8], by decide⟩

end MathPapers.Combinatorics.BKWTenFiveHosts
