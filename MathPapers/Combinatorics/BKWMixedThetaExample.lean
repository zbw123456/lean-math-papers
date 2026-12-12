import MathPapers.Combinatorics.BKWMixedThetaCommon

namespace MathPapers.Combinatorics.BKWMixedThetaExample
open Finset

open BKWMixedThetaPath BKWMixedThetaGuard BKWMixedThetaShared BKWMixedThetaMissing

theorem bad : ¬ Good {0,1} {0,1} {0,2} {1,2} {1,3} {0,3} := by
  unfold Good Pass
  decide

theorem repair :
    ∃ c ∈ ({4,5} : Finset ℕ), ∃ d ∈ ({4,5} : Finset ℕ), c ≠ d ∧
      Safe {0,1,2,3,4} {4,5,6} {0,1,2,3} c d ∧
      Good {0,1} {0,1} (({0,2,4} : Finset ℕ).erase c) {1,2}
        (({1,3,5} : Finset ℕ).erase d) {0,3} := by
  apply BKWMixedThetaSolve.solve (a:=4) (b:=5) <;> try decide
  exact ⟨{0,1},by decide,by decide,by decide⟩

theorem common :
    ∃ a ∈ ({0,1} : Finset ℕ), ∃ b ∈ ({0,1} : Finset ℕ),
      Joint {0,1,2,3,4} {0,1,2,3,4} {0,1,2,3} {0,1,2,3} {0,1,2,3} a b ∧
      ∃ u ∈ ({0,1,2} : Finset ℕ), ∃ v ∈ ({0,1,2} : Finset ℕ),
        u ≠ a ∧ v ≠ b ∧ Paint {0,1} {1,2} {0,2} {1,2} u v := by
  apply BKWMixedThetaCommon.solve <;> decide

end MathPapers.Combinatorics.BKWMixedThetaExample
