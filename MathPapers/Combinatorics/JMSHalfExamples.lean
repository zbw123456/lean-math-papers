import MathPapers.Combinatorics.JMSHalfAPI

/-! Halfedge-only examples at a single host. The last two test distinct colour count and degree. -/
namespace MathPapers.Combinatorics.JMSHalfExamples
open BKWCut BKWSevenChoice BKWVariableLists JMSHalfAPI

def one : Multi 1 0 := ⟨#v[],#v[],fun i => Fin.elim0 i⟩
def atZero {h : ℕ} (_ : Fin h) : Fin 1 := 0
def repeated : Input 3 ℕ := Vector.replicate 3 [1,1,2,2,3]

example : (run one atZero (palette 1 5) (palette 0 5) (palette 3 4)).isSome = true := by decide
example : (run one atZero (palette 1 5) (palette 0 5) repeated).isSome = false := by decide
example : (run one atZero (palette 1 5) (palette 0 5) (palette 4 5)).isSome = false := by decide

end MathPapers.Combinatorics.JMSHalfExamples
