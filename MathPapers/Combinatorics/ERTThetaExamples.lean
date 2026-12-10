import MathPapers.Combinatorics.ERTThetaAlgorithm

/-! Explicit outputs on a length-four spine and a forbidden length-one spine. -/
namespace MathPapers.Combinatorics.ERTThetaExamples

open ERTThetaAlgorithm ERTPathLists

def pair (x y : ℕ) (ne : x ≠ y) : Palette ℕ :=
  ⟨fun b => if b then y else x,by intro i j eq; cases i <;> cases j <;> simp_all⟩

theorem length_four :
    solve (pair 0 1 (by decide)) (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 1 3 (by decide))
      [pair 1 2 (by decide),pair 2 3 (by decide),pair 0 1 (by decide)] =
      (some ⟨false,false,[true],[false],[false,false,true]⟩,23) := by decide

theorem odd_obstruction : let p := pair 0 1 (by decide); solve p p p p [] = (none,26) := by decide

end MathPapers.Combinatorics.ERTThetaExamples
