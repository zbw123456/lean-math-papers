import MathPapers.Combinatorics.BKWFourTrace

/-! Reduction of the balanced order-four coefficient to the compact
weighted scan by coordinate moments and the column omission formula. -/
namespace MathPapers.Combinatorics.BKWFourCoefficient

open Finset MvPolynomial BKWGridDifference BKWFourSchedule BKWFourPolynomial BKWFourGuards
open BKWFourWeights BKWFourTrace
open scoped BigOperators

theorem coefficient_of_scan
    (value : scan rows anchors = 108032597924873014080375599300345856) :
    polynomial.coeff target = 576 := by
  have bound : polynomial.totalDegree ≤ ∑ v, target v := by
    simp only [target_apply]
    exact (by decide : (∑ v, degreeAt v) = 96) ▸ degree_bound
  have extracted := BKWTensorDifference.coefficient point weightAt leading target
    (fun v _ h => BKWFourPolynomial.moments v h) polynomial bound
  have scaled :
      (20160^4*144) * scan rows anchors =
      1719926784 * ∑ c, coreScore c * ∏ j, column j (leftColours c) (fun i => edgeColours c i j) := by
    rw [folded_eq,Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun c _ => scalar_identity c
  rw [←split_grid,extracted,value] at scaled
  have h : (∏ v, leading v) = 6^4*24^16*20160^4 := by decide
  rw [h] at scaled
  omega

end MathPapers.Combinatorics.BKWFourCoefficient
