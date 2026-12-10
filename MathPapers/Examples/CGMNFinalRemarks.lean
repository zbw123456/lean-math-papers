import MathPapers.Combinatorics.CGMNNonregularExamples
import MathPapers.Combinatorics.CGMNPartialExample

namespace MathPapers.Examples.CGMNFinalRemarks
open MathPapers.Combinatorics

example : IsLeast {k | BKWSevenChoice.totalChoosable
    (CGMNSubgraphRows.rows (CGMNNonregularExamples.S 3 (by decide))) k} 5 :=
  (CGMNNonregularExamples.nonregular_gap 3 (by decide)).2.2.2.2

example : ¬∃ d, ∀ v, (BKWCut.star
    (CGMNSubgraphRows.rows (CGMNNonregularExamples.S 3 (by decide))) v).card = d :=
  (CGMNNonregularExamples.nonregular_gap 3 (by decide)).1

example : ¬CGMNReplacementBounds.ordinaryColorable (CGMNPartialReplacement.graph
    (CGMNCompleteBase.base 4) (CGMNCompleteBase.numbering 4) CGMNPartialExample.replaced) 5 :=
  CGMNPartialExample.partial_k44.2.2

end MathPapers.Examples.CGMNFinalRemarks
