import MathPapers.Combinatorics.BKWCrownLatinBranch0
import MathPapers.Combinatorics.BKWCrownLatinBranch1
import MathPapers.Combinatorics.BKWCrownLatinBranch2
import MathPapers.Combinatorics.BKWCrownLatinBranch3
import MathPapers.Combinatorics.BKWCrownLatinBranch4
import MathPapers.Combinatorics.BKWCrownLatinBranch5

/-! Finite certificate for the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatinExhaustion

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData
open BKWCrownLatinBranch0
open BKWCrownLatinBranch1
open BKWCrownLatinBranch2
open BKWCrownLatinBranch3
open BKWCrownLatinBranch4
open BKWCrownLatinBranch5

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem exhaustive : squares = listed := by
  unfold squares
  rw [←table_eq]
  change searchWith table [3, 2, 1, 0] [[0, 1, 2, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 0, 2, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 2, 0, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 2, 3, 0, 4]] ++
    (searchWith table [3, 2, 1, 0] [[0, 2, 1, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 0, 1, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 1, 0, 3, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 1, 3, 0, 4]] ++
    (searchWith table [3, 2, 1, 0] [[0, 2, 3, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 0, 3, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 3, 0, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[2, 3, 1, 0, 4]] ++
    (searchWith table [3, 2, 1, 0] [[0, 1, 3, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 0, 3, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 3, 0, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[1, 3, 2, 0, 4]] ++
    (searchWith table [3, 2, 1, 0] [[0, 3, 1, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 0, 1, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 1, 0, 2, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 1, 2, 0, 4]] ++
    (searchWith table [3, 2, 1, 0] [[0, 3, 2, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 0, 2, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 2, 0, 1, 4]] ++
    (searchWith table [3, 2, 1, 0] [[3, 2, 1, 0, 4]] ++ []))))))))))))))))))))))) = listed
  simp only [branch_0, branch_1, branch_2, branch_3, branch_4, branch_5, branch_6, branch_7, branch_8, branch_9, branch_10, branch_11, branch_12, branch_13, branch_14, branch_15, branch_16, branch_17, branch_18, branch_19, branch_20, branch_21, branch_22, branch_23]
  rfl

theorem checked : listed.all (fun b => decide (valid b)) = true := by decide

theorem valid_squares (b : Grid) (hb : b ∈ squares) : valid b := by
  rw [exhaustive] at hb
  exact of_decide_eq_true ((List.all_eq_true.mp checked) b hb)

end MathPapers.Combinatorics.BKWCrownLatinExhaustion
