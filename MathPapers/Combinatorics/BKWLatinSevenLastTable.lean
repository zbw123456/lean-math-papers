import MathPapers.Combinatorics.BKWLatinSevenLast7

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLastTable

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem checked : Pass BKWLatinSevenTree.table 0 4110 lastPairs := by
  rw [lastPairs,BKWLatinSevenData3.checked,BKWLatinSevenData4.checked]
  exact pass_pairs_append BKWLatinSevenLast0.group_0 (pass_pairs_append BKWLatinSevenLast0.group_1 (pass_pairs_append BKWLatinSevenLast1.group_2 (pass_pairs_append BKWLatinSevenLast1.group_3 (pass_pairs_append BKWLatinSevenLast2.group_4 (pass_pairs_append BKWLatinSevenLast2.group_5 (pass_pairs_append BKWLatinSevenLast3.group_6 (pass_pairs_append BKWLatinSevenLast3.group_7 (pass_pairs_append BKWLatinSevenLast4.group_8 (pass_pairs_append BKWLatinSevenLast4.group_9 (pass_pairs_append BKWLatinSevenLast5.group_10 (pass_pairs_append BKWLatinSevenLast5.group_11 (pass_pairs_append BKWLatinSevenLast6.group_12 (pass_pairs_append BKWLatinSevenLast6.group_13 (BKWLatinSevenLast7.group_14))))))))))))))

theorem certified (m : Term) : chunk m = total (firstPairs.map compress) (score BKWLatinSevenTree.table m) := by
  apply chunk_from_table _ _ _ BKWLatinSevenTree.sorted
  rw [BKWLatinSevenTree.size]
  exact checked

end MathPapers.Combinatorics.BKWLatinSevenLastTable
