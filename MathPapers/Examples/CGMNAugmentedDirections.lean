import MathPapers.Combinatorics.CGMNAugmentedDirections

namespace MathPapers.Examples.CGMNAugmentedDirections

open Finset MathPapers.Combinatorics CGMNRankProfile

/-- At t=3 a low cell needs three list colors while the adjacent high cell needs four. -/
example : (CGMNAugmentedDirections.prescribed (E (0 : Fin 2) 0),
    CGMNAugmentedDirections.prescribed (E (0 : Fin 2) 1)) = (2,3) := by decide

/-- Different edge-list sizes on the six cells of K₂,₃. -/
example : Nonempty (CompleteTotalLists.Coloring (fun _ : Fin 2 => range 5)
    (fun _ : Fin 3 => range 3) (fun i j => range (3 + JanssenRectangle.high i j))) := by
  apply CGMNAugmentedDirections.profile_coloring <;> simp

/-- With t=1 the single real column vertex can have any singleton list. -/
example (c : ℕ) : Nonempty (CompleteTotalLists.Coloring (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => {c}) (fun i _ => i.elim0)) := by
  apply CGMNAugmentedDirections.profile_coloring
  · intro i; exact i.elim0
  · simp
  · intro i; exact i.elim0

end MathPapers.Examples.CGMNAugmentedDirections
