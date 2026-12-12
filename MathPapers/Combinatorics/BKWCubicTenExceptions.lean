import MathPapers.Combinatorics.BKWCubicTenPeel

/-! The three noncubic edge-maximal 5 by 5 boards. Delete adjacent
degree-two vertices, restore the two outside edges and their common edge,
then colour the deleted vertices. -/
namespace MathPapers.Combinatorics.BKWCubicTenExceptions
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction

def graph0 : Multi 10 13 := ⟨#v[0,0,1,1,2,2,2,3,3,3,4,4,4],#v[5,6,5,6,7,8,9,7,8,9,7,8,9],by decide⟩

theorem host0 : mixedChoosable graph0 5 4 := by
  let S : Finset (Fin 10) := (univ.erase 0).erase 5
  let tail : List (Item 10 13) := [.inr 1,.inr 2,.inr 0,.inl 0,.inl 5]
  apply BKWCubicTenPeel.from_eight graph0 (by unfold simple Function.Injective; decide)
    (fun x => decide (5≤x.val)) (by unfold twoColor; decide) (by decide) S (by decide) tail
  decide

def graph1 : Multi 10 14 := ⟨#v[0,0,1,1,1,2,2,2,3,3,3,4,4,4],#v[5,6,5,6,7,5,8,9,7,8,9,7,8,9],by decide⟩

theorem host1 : mixedChoosable graph1 5 4 := by
  let S : Finset (Fin 10) := (univ.erase 0).erase 6
  let tail : List (Item 10 14) := [.inr 0,.inr 3,.inr 1,.inl 0,.inl 6]
  apply BKWCubicTenPeel.from_eight graph1 (by unfold simple Function.Injective; decide)
    (fun x => decide (5≤x.val)) (by unfold twoColor; decide) (by decide) S (by decide) tail
  decide

def graph2 : Multi 10 14 := ⟨#v[0,0,1,1,1,2,2,2,3,3,3,4,4,4],#v[5,6,5,7,8,5,7,9,6,8,9,7,8,9],by decide⟩

theorem host2 : mixedChoosable graph2 5 4 := by
  let S : Finset (Fin 10) := (univ.erase 0).erase 6
  let tail : List (Item 10 14) := [.inr 0,.inr 8,.inr 1,.inl 0,.inl 6]
  apply BKWCubicTenPeel.from_eight graph2 (by unfold simple Function.Injective; decide)
    (fun x => decide (5≤x.val)) (by unfold twoColor; decide) (by decide) S (by decide) tail
  decide

end MathPapers.Combinatorics.BKWCubicTenExceptions
