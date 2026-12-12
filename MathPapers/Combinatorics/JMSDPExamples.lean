import MathPapers.Combinatorics.JMSDPWork

/-! Running the search on singleton rows tests both branches below the sufficient budgets. -/
namespace MathPapers.Combinatorics.JMSDPExamples
open JMSRingShortest JMSDPSolver

def shared (_ : Circ 0) : Fin 1 := 0
def row (x : ℕ) (i : Circ 0) := [x+i.val]

example : (run shared (row 0) (row 3) (row 6)).isSome = true := by decide
example : (run shared (row 0) (row 3) (fun _ => [6])).isSome = false := by decide
example : (run shared (row 0) (fun _ => []) (row 6)).isSome = false := by decide

end MathPapers.Combinatorics.JMSDPExamples
