import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch4

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_16 : searchWith table [3, 2, 1, 0] [[0, 3, 1, 2, 4]] = block16 := by decide

theorem branch_17 : searchWith table [3, 2, 1, 0] [[3, 0, 1, 2, 4]] = block17 := by decide

theorem branch_18 : searchWith table [3, 2, 1, 0] [[3, 1, 0, 2, 4]] = block18 := by decide

theorem branch_19 : searchWith table [3, 2, 1, 0] [[3, 1, 2, 0, 4]] = block19 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch4
