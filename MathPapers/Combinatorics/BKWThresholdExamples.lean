import MathPapers.Combinatorics.BKWThresholdCorollary

/-! A four-row parallel bundle exceeds the direct JMS degree cap. -/
namespace MathPapers.Combinatorics.BKWThresholdExamples
open BKWCut BKWVariableLists BKWThresholdAPI BKWThresholdKernel BKWThresholdTransfer BKWShannon

def bundle : Multi 2 4 := ⟨#v[0,1,0,1],#v[1,0,1,0],by decide⟩
def vertices : Input 2 ℕ := #v[[0,1,2,3,4,5],[0,1,2,3,4,5]]
def edges : Input 4 ℕ := Vector.replicate 4 [0,1,2,3,4]

example : maxDegree bundle = 4 := by decide
example : kernel bundle 6 5 = ∅ := by decide
example : kernel bundle 5 5 = Finset.univ := by decide

theorem succeeds : ∃ w, run bundle 6 5 vertices edges = some w ∧
    BKWTotalColoring.totalLegal bundle vertices edges w :=
  success _ _ _ (by unfold Allowed; decide)

theorem rejects : run bundle 5 5 vertices edges = none :=
  (failure ..).mpr (by unfold Allowed; decide)

end MathPapers.Combinatorics.BKWThresholdExamples
