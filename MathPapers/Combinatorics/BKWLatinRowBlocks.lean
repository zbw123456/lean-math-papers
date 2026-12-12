import MathPapers.Combinatorics.BKWLatinIndex

/-! Small kernel-reduced blocks for the finite second-row classification. -/
namespace MathPapers.Combinatorics.BKWLatinRowBlocks

open Finset BKWLatinIndex
open scoped BigOperators

def combine (a : Fin 24) (b : Fin 30) : Fin 720 := finProdFinEquiv (a,b)

def count : Fin 24 → ℕ := ![0,0,0,0,0,8,8,8,0,8,8,8,0,8,8,8,0,8,8,8,0,8,8,8]

def Good (a : Fin 24) := (∀ b, Verified (combine a b)) ∧
  (∑ b, if long (combine a b) then (1:ℕ) else 0) = count a

instance (a : Fin 24) : Decidable (Good a) := inferInstanceAs (Decidable ((_ : Prop) ∧ _))

end MathPapers.Combinatorics.BKWLatinRowBlocks
