import MathPapers.Combinatorics.BKWCrownPolynomial

/-! Direct finite evaluation on an affine square, an opposite-sign square and a
constant colouring. These tests use no generic coefficient result. -/
namespace MathPapers.Combinatorics.BKWCrownExamples

open BKWCrownLatin BKWCrownGrid BKWCrownPolynomial

def affine : Coloring
  | .inl j => j
  | .inr (i,j) => 3*(i+j)

def oddRows : I → I → I :=
  ![![0,2,1,4,3],![3,1,4,0,2],![4,3,2,1,0],![2,4,0,3,1],![1,0,3,2,4]]

def opposite : Coloring
  | .inl j => j
  | .inr (i,j) => oddRows i j

theorem positive : score affine = 24^30 := by decide

theorem negative : score opposite = -(24^30) := by decide

theorem repeated : score (fun _ => 0) = 0 := by decide

end MathPapers.Combinatorics.BKWCrownExamples
