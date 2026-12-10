import MathPapers.Combinatorics.CGMNTheoremTwo
import MathPapers.Combinatorics.CGMNCompleteBase
import MathPapers.Examples.CGMNReplacement

namespace MathPapers.Examples.CGMNGap

open MathPapers.Combinatorics CGMNReplacement CGMNReplacementBounds BKWSevenChoice
open MathPapers.Examples.CGMNReplacement

theorem k4_simple : BKWSevenSurface.simple k4 := by unfold BKWSevenSurface.simple; decide

-- Noel's 20-vertex replacement has exact list total chromatic number five.
example : let J := graph k4 (number k4 k4_regular)
          IsLeast {k | ordinaryColorable J k} 4 ∧ IsLeast {k | totalChoosable J k} 5 :=
  CGMNTheoremTwo.theorem_2 k4 (by decide) (by decide) k4_simple k4_regular

-- A cubic multigraph with two vertices admits no K₄ subdivision of its base.
example : ¬ Nonempty (CGMNSubdivision.Model (CGMNTheoremTwo.underlying parallelBase)) := by
  rintro ⟨M⟩
  have bound := Fintype.card_le_of_injective M.branch M.branch.injective
  simp at bound

-- The corresponding replacement is simple even for this parallel-edge input.
example : BKWSevenSurface.simple (graph parallelBase (number parallelBase parallel_regular)) :=
  CGMNReplacementSimple.replacement_simple _ _

-- The bipartite cubic family has a different base, K₃,₃.
example : IsLeast {k | totalChoosable (CGMNCompleteBase.replacement 3) k} 5 :=
  (CGMNCompleteBase.bipartite_gap 3 (by decide)).2.2

end MathPapers.Examples.CGMNGap
