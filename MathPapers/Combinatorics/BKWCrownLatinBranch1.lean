import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch1

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_4 : searchWith table [3, 2, 1, 0] [[0, 2, 1, 3, 4]] = block4 := by decide

theorem branch_5 : searchWith table [3, 2, 1, 0] [[2, 0, 1, 3, 4]] = block5 := by decide

theorem branch_6 : searchWith table [3, 2, 1, 0] [[2, 1, 0, 3, 4]] = block6 := by decide

theorem branch_7 : searchWith table [3, 2, 1, 0] [[2, 1, 3, 0, 4]] = block7 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch1
