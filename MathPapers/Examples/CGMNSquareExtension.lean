import MathPapers.Combinatorics.CGMNSquareExtension

namespace MathPapers.Examples.CGMNSquareExtension

open Finset MathPapers.Combinatorics CGMNSquareExtension CompleteTotalLists

-- The two palettes share 1. Every edge receives exactly four colours.
def overlapping (i : Fin 3) (_ : Fin 3) : Finset ℕ :=
  if i = Fin.last 2 then {0,1,2,3} else {1,4,5,6}

example : ∀ i j, (overlapping i j).card = 4 := by decide

example : ¬Disjoint (overlapping 2 1) (overlapping 0 1) := by decide

theorem overlap_hall : ∀ S : Finset (Fin 3), S.card ≤ (S.biUnion (choices overlapping 0)).card := by
  decide

example : Nonempty (Coloring (a := 3) (t := 3) (fun _ => range 5) (fun _ => range 5) overlapping) := by
  apply hall_extension _ _ _ 0 (by decide) overlap_hall <;> decide

-- With all four edge colours shared, the Hall test can fail on just one column.
example : (choices (r := 2) (fun _ _ => range 4) 0 1) = ∅ := by decide

-- The t=1 boundary has just the precoloured star and its opposite endpoint.
example : Nonempty (Coloring (a := 1) (t := 1) (fun _ => {0}) (fun _ => {0,1,2})
    (fun _ _ => {0,1})) := by
  exact triangular_square (r := 0) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

end MathPapers.Examples.CGMNSquareExtension
