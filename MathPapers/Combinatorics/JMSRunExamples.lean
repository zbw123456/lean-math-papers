import MathPapers.Combinatorics.JMSRunAPI

/-! Small inputs exercising distinct branches, with mixed row orientations. -/
namespace MathPapers.Combinatorics.JMSRunExamples
open BKWCut BKWSevenChoice JMSRunAPI

def zero : Multi 0 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩
def triple : Multi 2 3 := ⟨#v[0,1,0],#v[1,0,1],by decide⟩
def triangle : Multi 3 3 := ⟨#v[0,2,2],#v[1,1,0],by decide⟩
def doubled : Multi 3 4 := ⟨#v[0,1,2,2],#v[1,0,1,0],by decide⟩
def complete : Multi 4 6 := ⟨#v[0,2,2,0,3,2],#v[1,1,0,3,1,3],by decide⟩

theorem uniform {n m : ℕ} (G : Multi n m) (cap : BKWShannon.maxDegree G ≤ 3) :
    ∃ w, run G (palette n 5) (palette m 5) = some w ∧
      BKWTotalColoring.totalLegal G (palette n 5) (palette m 5) w := by
  apply success _ _ _ _ _ cap <;> intro i <;> simp [palette_get]

example : (run zero (palette 0 5) (palette 0 5)).isSome = true := by decide
example : (run triple (palette 2 4) (palette 3 5)).isSome = false := by decide
example : (run triangle (palette 3 5) (palette 3 5)).isSome = true := by decide
example : (run doubled (palette 3 5) (palette 4 5)).isSome = true := by decide
example : (run complete (palette 4 5) (palette 6 5)).isSome = true := by decide

end MathPapers.Combinatorics.JMSRunExamples
