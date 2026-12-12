import MathPapers.Combinatorics.BKWThresholdSupport
import MathPapers.Combinatorics.JMSBoundSubcubic
import MathPapers.Combinatorics.JMSWalkExamples

/-! Subcubic residual graphs suffice when both budgets are at least five. -/
namespace MathPapers.Combinatorics.BKWThresholdApplications
open BKWCut BKWShannon BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions
  BKWSevenChoice JMSWalkExamples
variable {n m a b D : ℕ}

theorem residual (G : Multi n m) (v : 5 ≤ a) (e : 5 ≤ b)
    (cap : maxDegree (graph G a b) ≤ 3) : mixedChoosable G a b :=
  (iff_kernel G a b).mpr
    (BKWCoreReduction.monotone_lists _ (a := 5) (b := 5) (JMSBoundSubcubic.subcubic _ cap) v e)

theorem mixed (G : Multi n m) (large : 4 ≤ D)
    (cap : maxDegree (graph G (D+2) (D+1)) ≤ 3) : mixedChoosable G (D+2) (D+1) :=
  residual G (by omega) (by omega) cap

theorem uniform (G : Multi n m) (large : 3 ≤ D)
    (cap : maxDegree (graph G (D+2) (D+2)) ≤ 3) : totalChoosable G (D+2) :=
  residual G (a := D+2) (b := D+2) (by omega) (by omega) cap

example : kernel triangle 4 3 = Finset.univ := by decide
example : kernel triangle 5 4 = ∅ := by decide
example : kernel pair 5 4 = ∅ := by decide
example : kernel pair 4 4 = Finset.univ := by decide

end MathPapers.Combinatorics.BKWThresholdApplications
