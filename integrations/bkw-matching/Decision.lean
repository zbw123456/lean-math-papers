import OAI.Computability.MatchingCount.BinarySolve

/-! The upstream routine is deterministic. Its exact zero test supplies a
perfect-matching decision for unit-multiplicity edge records. -/
namespace MathPapers.BKWMatchingDecision
open OAI.BinaryMatching OAI.BinaryMatching.Raw.InputData

def feasible (G : Input) := runInput (encodeInput G) ≠ []

theorem feasible_iff (G : Input) : feasible G ↔ count G ≠ 0 := by
  rw [feasible,runInput_encoded]
  exact not_congr ((Parse.bits_nil_iff _).trans (sparseEstimate_correct G).2.2)

#print axioms feasible_iff
#print axioms OAI.BinaryMatching.Raw.InputData.runInput_poly
#print axioms OAI.BinaryMatching.Raw.InputData.deterministic_approximate_counting

end MathPapers.BKWMatchingDecision
