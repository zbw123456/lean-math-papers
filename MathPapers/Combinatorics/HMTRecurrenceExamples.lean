import MathPapers.Combinatorics.HMTSquareWitness
import MathPapers.Combinatorics.HMTParityCount

/-! The three-colour construction gives the Fano triples on both shores, up to reordering. -/
namespace MathPapers.Combinatorics.HMTRecurrenceExamples
open Finset HMTSquareWitness HMTCorollaryThree

def rename (x : ℕ) : ℕ := [0,1,2,5,4,6,3][x]?.getD x

theorem fano_same : univ.image (assignment true 3) = univ.image (assignment false 3) := by decide

theorem fano_pairs : ∀ i j : Fin 7, i ≠ j →
    ∃! v : Fin (width 3), i.val ∈ assignment true 3 v ∧ j.val ∈ assignment true 3 v := by
  unfold ExistsUnique
  decide

theorem fano_ert :
    (univ.image fun i => (assignment true 3 i).image rename) =
      (univ.image fun i => (ERTSevenTriples.line i).toFinset.image Fin.val) := by decide

theorem widths : [width 1,width 2,width 3,width 4,width 5,width 6,width 7] = [1,3,7,20,51,152,421] := by decide

theorem even_rows : assignment true 4 = fourLeft ∧ assignment false 4 = fourRight ∧
    assignment true 6 = sixLeft ∧ assignment false 6 = sixRight := ⟨rfl,rfl,rfl,rfl⟩

example : fourLeft 0 = {0,1,9,10} := by decide

example : sixLeft 0 = {0,1,12,13,21,22} := by decide

end MathPapers.Combinatorics.HMTRecurrenceExamples
