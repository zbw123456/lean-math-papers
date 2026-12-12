import MathPapers.Combinatorics.BKWCrownPlusLists
import MathPapers.Combinatorics.BKWCrownBoundary

/-! Combine the prime and prolonged families with the low-order exceptions. -/
namespace MathPapers.Combinatorics.BKWCrownPlusSmall

open BKWCrownGeneralGraph BKWSectionSevenQuestions BKWSevenChoice
variable {n : ℕ}

theorem small (h : n+1 ≤ 8) :
    IsLeast {k | totalChoosable (graph n) k} (if n=1 then 3 else n+1) := by
  by_cases low : n+1 ≤ 5
  · exact BKWCrownBoundary.small low
  have cases : n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl
  · exact BKWCrownPlusLists.six
  · exact BKWCrownGeneralLists.order_seven
  · exact BKWCrownPlusLists.eight

theorem small_conjecture_C (h : n+1 ≤ 8) : mixedChoosable (graph n)
    (BKWShannon.maxDegree (graph n)+2) (BKWShannon.maxDegree (graph n)+1) := by
  by_cases low : n+1 ≤ 5
  · exact BKWCrownBoundary.small_conjecture_C low
  have upper := (small h).1
  rw [if_neg (by omega : n ≠ 1)] at upper
  rw [maximum]
  intro V E hv he
  exact upper V E (fun i => (Nat.le_succ _).trans (hv i)) he

end MathPapers.Combinatorics.BKWCrownPlusSmall
