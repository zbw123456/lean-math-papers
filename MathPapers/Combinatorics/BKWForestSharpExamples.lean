import MathPapers.Combinatorics.BKWForestExamples
import MathPapers.Combinatorics.BKWForestSharp

namespace MathPapers.Combinatorics.BKWForestSharpExamples

open BKWCut BKWForestLeaves BKWForestExamples BKWForestSharp
open CGMNReplacementBounds BKWSevenChoice

abbrev Exact {n m : ℕ} (G : Multi n m) (k : ℕ) :=
  IsLeast {q | ordinaryColorable G q} k ∧ IsLeast {q | totalChoosable G q} k

example : Exact (emptyRows 0) 0 :=
  exact_numbers _ (acyclic_of_two_keys _ (by decide))

example : Exact (emptyRows 3) 1 :=
  exact_numbers _ (acyclic_of_two_keys _ (by decide))

example : Exact parallelStar 4 :=
  exact_numbers _ (acyclic_of_two_keys _ (by decide))

/-- The third vertex is isolated; each of the first two is incident
with all three edges. -/
def fullBundle : Multi 3 3 := ⟨#v[0,1,0], #v[1,0,1], by decide⟩

example : Exact fullBundle 5 :=
  exact_numbers _ (acyclic_of_two_keys _ (by decide))

end MathPapers.Combinatorics.BKWForestSharpExamples
