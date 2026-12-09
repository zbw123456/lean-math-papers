import MathPapers.Combinatorics.ListColorSearch
import MathPapers.Examples.PlanarColorSigns

open MathPapers.Combinatorics.AlonGraphSearch MathPapers.Examples.PlanarColorSigns

namespace MathPapers.Examples.PlaneEdgeSearch

/-- Edge zero repeats a label, and edge five has a different palette. -/
def tetraLists (e : Fin 6) : List ℕ :=
  if e = 0 then [0, 0, 1, 2] else if e = 5 then [3, 1, 2] else [0, 1, 2]

theorem tetraLists_card (e : Fin 6) : (tetraLists e).toFinset.card = 3 := by
  fin_cases e <;> decide

-- Exercise the executable search, including failure below the three-colour threshold.
#guard (findPlaneEdges tetraStar tetraStar_injective tetraLists).map List.ofFn == some [0, 1, 2, 2, 1, 3]
#guard (findPlaneEdges tetraStar tetraStar_injective (fun _ => [false, true])).isNone

end MathPapers.Examples.PlaneEdgeSearch
