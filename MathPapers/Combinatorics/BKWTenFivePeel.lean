import MathPapers.Combinatorics.BKWCubicTenPeel

/-! Extend a nine-vertex induced table 
by filling the remaining objects in an order with verified conflict counts. -/
namespace MathPapers.Combinatorics.BKWTenFivePeel
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreSets BKWCoreCircuits
variable {n m : ℕ}

theorem base (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤4) (S : Nodes n) (ord : size S≤9) : mixedChoosable (induced G S) 6 5 := by
  have deg := (BKWSmallComponents.induced_cap G S).trans cap
  intro V E hv he
  exact BKWMixedNine.nine (induced G S) (BKWCubicSmallOrder.induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ord V E
    (fun x => (by omega : maxDegree (induced G S)+2≤6).trans (hv x))
    (fun e => (by omega : maxDegree (induced G S)+1≤5).trans (he e))

theorem peel (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤4) (S : Nodes n) (ord : size S≤9) (xs)
    (ok : BKWCubicTenPeel.passes G 6 5 (active G S) xs) : mixedChoosable G 6 5 :=
  BKWCubicTenPeel.peel G S 6 5 xs ok (base G hs s bp cap S ord)

end MathPapers.Combinatorics.BKWTenFivePeel
