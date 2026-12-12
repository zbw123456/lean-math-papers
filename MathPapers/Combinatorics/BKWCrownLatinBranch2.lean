import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch2

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_8 : searchWith table [3, 2, 1, 0] [[0, 2, 3, 1, 4]] = block8 := by decide

theorem branch_9 : searchWith table [3, 2, 1, 0] [[2, 0, 3, 1, 4]] = block9 := by decide

theorem branch_10 : searchWith table [3, 2, 1, 0] [[2, 3, 0, 1, 4]] = block10 := by decide

theorem branch_11 : searchWith table [3, 2, 1, 0] [[2, 3, 1, 0, 4]] = block11 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch2
