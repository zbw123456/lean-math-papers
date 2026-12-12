import MathPapers.Combinatorics.BKWCrownLatinData

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinBranch0

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem branch_0 : searchWith table [3, 2, 1, 0] [[0, 1, 2, 3, 4]] = block0 := by decide

theorem branch_1 : searchWith table [3, 2, 1, 0] [[1, 0, 2, 3, 4]] = block1 := by decide

theorem branch_2 : searchWith table [3, 2, 1, 0] [[1, 2, 0, 3, 4]] = block2 := by decide

theorem branch_3 : searchWith table [3, 2, 1, 0] [[1, 2, 3, 0, 4]] = block3 := by decide


end MathPapers.Combinatorics.BKWCrownLatinBranch0
