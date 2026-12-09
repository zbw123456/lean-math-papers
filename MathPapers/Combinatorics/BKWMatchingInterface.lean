import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-! Common interface for a deterministic decision on labelled simple graphs.
A query is a list of strictly increasing endpoint pairs. -/
namespace MathPapers.Combinatorics.BKWMatchingInterface

abbrev Pair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def covers {n} (e : Pair n) (x : Fin n) := e.val.1 = x ∨ e.val.2 = x

def matching {n} (P : Finset (Pair n)) := ∀ v, ∃! e : Pair n, e ∈ P ∧ covers e v

def feasible {n} (rows : List (Pair n)) := ∃ P : Finset (Pair n), matching P ∧ ∀ e ∈ P, e ∈ rows

abbrev Decision := (n : ℕ) → List (Pair n) → Bool

def correct (d : Decision) := ∀ n rows, d n rows = true ↔ feasible rows

end MathPapers.Combinatorics.BKWMatchingInterface
