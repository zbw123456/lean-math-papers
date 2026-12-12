import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch5

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_20 : searchWith table [3, 2, 1, 0] [[0, 3, 2, 1, 4]] = block20 := by decide

theorem branch_21 : searchWith table [3, 2, 1, 0] [[3, 0, 2, 1, 4]] = block21 := by decide

theorem branch_22 : searchWith table [3, 2, 1, 0] [[3, 2, 0, 1, 4]] = block22 := by decide

theorem branch_23 : searchWith table [3, 2, 1, 0] [[3, 2, 1, 0, 4]] = block23 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch5
