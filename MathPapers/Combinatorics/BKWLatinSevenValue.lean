import MathPapers.Combinatorics.BKWLatinSevenCount14

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenValue

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BKWLatinSevenCorrect
open scoped BigOperators

theorem tally : counts = (28512,26208) := by
  change total (rowTerms 2) chunk = _
  apply (congrArg (fun xs => total xs chunk) BKWLatinSevenData2.checked).trans
  exact BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenFirstTable.total_glue (BKWLatinSevenCount0.group_0) BKWLatinSevenCount1.group_1) BKWLatinSevenCount2.group_2) BKWLatinSevenCount3.group_3) BKWLatinSevenCount4.group_4) BKWLatinSevenCount5.group_5) BKWLatinSevenCount6.group_6) BKWLatinSevenCount7.group_7) BKWLatinSevenCount8.group_8) BKWLatinSevenCount9.group_9) BKWLatinSevenCount10.group_10) BKWLatinSevenCount11.group_11) BKWLatinSevenCount12.group_12) BKWLatinSevenCount13.group_13) BKWLatinSevenCount14.group_14

theorem signed_count : (∑ a : Fiber, ((BKWLatinSign.sign a.val.val.val : ℤˣ) : ℤ)) = 2304 :=
  signed_correct.trans ((congrArg balance tally).trans (by decide))

theorem populations : (∑ a : Fiber, unitTally (BKWLatinSign.sign a.val.val.val)) = (28512,26208) :=
  fiber_tally.trans tally

theorem fiber_card : Fintype.card Fiber = 54720 :=
  card_from_counts (fun a : Fiber => BKWLatinSign.sign a.val.val.val) (28512,26208) populations

theorem positive_card : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = 1} = 28512 :=
  positive_card_eq.trans (congrArg Prod.fst tally)

theorem negative_card : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = -1} = 26208 :=
  negative_card_eq.trans (congrArg Prod.snd tally)

end MathPapers.Combinatorics.BKWLatinSevenValue
