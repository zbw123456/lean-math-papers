import MathPapers.Combinatorics.JMSWalkFrame

/-! Tiny support-cycle searches. Parallel rows do not make a support two-cycle. -/
namespace MathPapers.Combinatorics.JMSWalkExamples
open BKWCut JMSWalkSearch JMSWalkWord

def triangle : Multi 3 3 := ⟨#v[0,2,2],#v[1,1,0],by decide⟩
def pair : Multi 2 3 := ⟨#v[0,1,0],#v[1,0,1],by decide⟩

example : (seek triangle 1).isSome = true := by decide
example : (seek pair 2).isSome = false := by decide
example : (seek triangle 0).isSome = false := by decide

end MathPapers.Combinatorics.JMSWalkExamples
