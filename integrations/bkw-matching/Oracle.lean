import Adapter

/-! Line-oriented service for the Lean 4.19 query interpreter. Sending
end of file terminates the otherwise reusable deterministic solver. -/
namespace MathPapers.BKWMatchingService
open MathPapers.Combinatorics.BKWMatchingWire

def answer (s : List Char) : Bool := !(OAI.BinaryMatching.Raw.InputData.runInput (bits s)).isEmpty

theorem answer_correct (n : ℕ) (rows : List (MathPapers.Combinatorics.BKWMatchingInterface.Pair n)) :
    answer (line (encode n rows)) = true ↔ MathPapers.Combinatorics.BKWMatchingInterface.feasible rows := by
  rw [answer,read_line]
  exact MathPapers.BKWMatchingAdapter.wire_decides n rows

#print axioms answer_correct

end MathPapers.BKWMatchingService

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let s := row.trimAscii.toString
    output.putStrLn (if MathPapers.BKWMatchingService.answer s.toList then "1" else "0")
    output.flush
