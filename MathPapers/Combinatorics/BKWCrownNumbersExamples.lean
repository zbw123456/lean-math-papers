import MathPapers.Combinatorics.BKWCrownNumbers

/-! No vertices, two isolated vertices, a full pair, and a pair with a leaf. -/
namespace MathPapers.Combinatorics.BKWCrownNumbersExamples
open BKWCut CGMNColorGap BKWCrownNumbers BKWCrownCoreExamples BKWForestSharp

def void : Multi 0 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

theorem void_values : totalNumber void = 0 ∧ totalListNumber void = 0 := by
  simpa only [show number void = 0 by decide] using empty_core void (by decide)

theorem isolated_values : totalNumber empty = 1 ∧ totalListNumber empty = 1 := by
  rw [← show number empty = 1 by decide]
  exact empty_core empty (by decide)

theorem pair_values : totalNumber pair = 4 ∧ totalListNumber pair = 4 := by
  rw [← show number pair = 4 by decide]
  exact empty_core pair (by decide)

theorem tail_values : totalNumber tail = 4 ∧ totalListNumber tail = 4 := by
  rw [← show number tail = 4 by decide]
  exact empty_core tail (by decide)

end MathPapers.Combinatorics.BKWCrownNumbersExamples
