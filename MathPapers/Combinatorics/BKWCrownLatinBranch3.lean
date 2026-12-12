import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch3

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_12 : searchWith table [3, 2, 1, 0] [[0, 1, 3, 2, 4]] = block12 := by decide

theorem branch_13 : searchWith table [3, 2, 1, 0] [[1, 0, 3, 2, 4]] = block13 := by decide

theorem branch_14 : searchWith table [3, 2, 1, 0] [[1, 3, 0, 2, 4]] = block14 := by decide

theorem branch_15 : searchWith table [3, 2, 1, 0] [[1, 3, 2, 0, 4]] = block15 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch3
