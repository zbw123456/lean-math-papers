import MathPapers.Combinatorics.BKWLatinSevenCount11

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount12

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_96 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (264,200) := by
  have part_96_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (11,3) := by decide
  have part_96_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (13,13) := by decide
  have part_96_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (15,23) := by decide
  have part_96_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (21,13) := by decide
  have part_96_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (37,21) := by decide
  have part_96_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (9,1) := by decide
  have part_96_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (5,5) := by decide
  have part_96_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (41,25) := by decide
  have part_96_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (38,22) := by decide
  have part_96_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (30,30) := by decide
  have part_96_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (19,19) := by decide
  have part_96_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (5,5) := by decide
  have part_96_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (13,13) := by decide
  have part_96_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (7,7) := by decide
  have part_96_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254167937040,496874294345824,true⟩)
    (v0 := (11,3)) (v1 := (13,13)) (v2 := (15,23)) (v3 := (21,13)) (v4 := (37,21)) (v5 := (9,1)) (v6 := (5,5)) (v7 := (41,25)) (v8 := (38,22)) (v9 := (30,30)) (v10 := (19,19)) (v11 := (5,5)) (v12 := (13,13)) (v13 := (7,7)) (v14 := (0,0))
    part_96_0 part_96_1 part_96_2 part_96_3 part_96_4 part_96_5 part_96_6 part_96_7 part_96_8 part_96_9 part_96_10 part_96_11 part_96_12 part_96_13 part_96_14

theorem row_97 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (220,252) := by
  have part_97_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (6,6) := by decide
  have part_97_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (11,11) := by decide
  have part_97_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (13,29) := by decide
  have part_97_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (20,12) := by decide
  have part_97_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (18,42) := by decide
  have part_97_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (13,13) := by decide
  have part_97_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (12,4) := by decide
  have part_97_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (32,40) := by decide
  have part_97_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (25,33) := by decide
  have part_97_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (29,21) := by decide
  have part_97_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (20,20) := by decide
  have part_97_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (7,7) := by decide
  have part_97_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (7,7) := by decide
  have part_97_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (7,7) := by decide
  have part_97_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35253368922128,496875892375648,false⟩)
    (v0 := (6,6)) (v1 := (11,11)) (v2 := (13,29)) (v3 := (20,12)) (v4 := (18,42)) (v5 := (13,13)) (v6 := (12,4)) (v7 := (32,40)) (v8 := (25,33)) (v9 := (29,21)) (v10 := (20,20)) (v11 := (7,7)) (v12 := (7,7)) (v13 := (7,7)) (v14 := (0,0))
    part_97_0 part_97_1 part_97_2 part_97_3 part_97_4 part_97_5 part_97_6 part_97_7 part_97_8 part_97_9 part_97_10 part_97_11 part_97_12 part_97_13 part_97_14

theorem row_98 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (252,220) := by
  have part_98_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (0,0) := by decide
  have part_98_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (17,9) := by decide
  have part_98_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (17,17) := by decide
  have part_98_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (16,16) := by decide
  have part_98_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (16,24) := by decide
  have part_98_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (23,23) := by decide
  have part_98_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (0,0) := by decide
  have part_98_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (40,40) := by decide
  have part_98_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (29,29) := by decide
  have part_98_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (35,19) := by decide
  have part_98_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (27,19) := by decide
  have part_98_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (7,7) := by decide
  have part_98_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (11,3) := by decide
  have part_98_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (14,14) := by decide
  have part_98_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219277619216,496944074981472,true⟩)
    (v0 := (0,0)) (v1 := (17,9)) (v2 := (17,17)) (v3 := (16,16)) (v4 := (16,24)) (v5 := (23,23)) (v6 := (0,0)) (v7 := (40,40)) (v8 := (29,29)) (v9 := (35,19)) (v10 := (27,19)) (v11 := (7,7)) (v12 := (11,3)) (v13 := (14,14)) (v14 := (0,0))
    part_98_0 part_98_1 part_98_2 part_98_3 part_98_4 part_98_5 part_98_6 part_98_7 part_98_8 part_98_9 part_98_10 part_98_11 part_98_12 part_98_13 part_98_14

theorem row_99 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (264,200) := by
  have part_99_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (28,28) := by decide
  have part_99_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (16,16) := by decide
  have part_99_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (20,20) := by decide
  have part_99_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (24,8) := by decide
  have part_99_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (7,7) := by decide
  have part_99_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (7,7) := by decide
  have part_99_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (33,17) := by decide
  have part_99_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (33,17) := by decide
  have part_99_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (6,6) := by decide
  have part_99_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (26,26) := by decide
  have part_99_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (24,8) := by decide
  have part_99_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (14,14) := by decide
  have part_99_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (6,6) := by decide
  have part_99_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (6,6) := by decide
  have part_99_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072112828560,549238404562784,false⟩)
    (v0 := (28,28)) (v1 := (16,16)) (v2 := (20,20)) (v3 := (24,8)) (v4 := (7,7)) (v5 := (7,7)) (v6 := (33,17)) (v7 := (33,17)) (v8 := (6,6)) (v9 := (26,26)) (v10 := (24,8)) (v11 := (14,14)) (v12 := (6,6)) (v13 := (6,6)) (v14 := (14,14))
    part_99_0 part_99_1 part_99_2 part_99_3 part_99_4 part_99_5 part_99_6 part_99_7 part_99_8 part_99_9 part_99_10 part_99_11 part_99_12 part_99_13 part_99_14

theorem row_100 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (252,220) := by
  have part_100_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (28,28) := by decide
  have part_100_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (24,16) := by decide
  have part_100_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (18,18) := by decide
  have part_100_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (14,14) := by decide
  have part_100_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (12,12) := by decide
  have part_100_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (18,18) := by decide
  have part_100_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (40,32) := by decide
  have part_100_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (33,25) := by decide
  have part_100_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (22,22) := by decide
  have part_100_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (13,13) := by decide
  have part_100_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (30,22) := by decide
  have part_100_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (0,0) := by decide
  have part_100_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (0,0) := by decide
  have part_100_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (0,0) := by decide
  have part_100_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072111804432,549238406611040,true⟩)
    (v0 := (28,28)) (v1 := (24,16)) (v2 := (18,18)) (v3 := (14,14)) (v4 := (12,12)) (v5 := (18,18)) (v6 := (40,32)) (v7 := (33,25)) (v8 := (22,22)) (v9 := (13,13)) (v10 := (30,22)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_100_0 part_100_1 part_100_2 part_100_3 part_100_4 part_100_5 part_100_6 part_100_7 part_100_8 part_100_9 part_100_10 part_100_11 part_100_12 part_100_13 part_100_14

theorem row_101 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (244,212) := by
  have part_101_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (20,20) := by decide
  have part_101_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (10,18) := by decide
  have part_101_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (14,22) := by decide
  have part_101_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (0,0) := by decide
  have part_101_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (15,15) := by decide
  have part_101_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (13,13) := by decide
  have part_101_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (32,32) := by decide
  have part_101_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (24,16) := by decide
  have part_101_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (22,14) := by decide
  have part_101_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (32,32) := by decide
  have part_101_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (28,12) := by decide
  have part_101_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (21,5) := by decide
  have part_101_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (0,0) := by decide
  have part_101_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (13,13) := by decide
  have part_101_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072047300624,549238535618656,false⟩)
    (v0 := (20,20)) (v1 := (10,18)) (v2 := (14,22)) (v3 := (0,0)) (v4 := (15,15)) (v5 := (13,13)) (v6 := (32,32)) (v7 := (24,16)) (v8 := (22,14)) (v9 := (32,32)) (v10 := (28,12)) (v11 := (21,5)) (v12 := (0,0)) (v13 := (13,13)) (v14 := (0,0))
    part_101_0 part_101_1 part_101_2 part_101_3 part_101_4 part_101_5 part_101_6 part_101_7 part_101_8 part_101_9 part_101_10 part_101_11 part_101_12 part_101_13 part_101_14

theorem row_102 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (212,244) := by
  have part_102_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (13,21) := by decide
  have part_102_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (14,14) := by decide
  have part_102_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (18,18) := by decide
  have part_102_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (0,0) := by decide
  have part_102_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (8,16) := by decide
  have part_102_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (10,26) := by decide
  have part_102_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (36,28) := by decide
  have part_102_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (25,17) := by decide
  have part_102_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (28,28) := by decide
  have part_102_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (23,31) := by decide
  have part_102_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (21,21) := by decide
  have part_102_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (8,8) := by decide
  have part_102_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (0,0) := by decide
  have part_102_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (8,16) := by decide
  have part_102_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9071248285712,549240133648480,true⟩)
    (v0 := (13,21)) (v1 := (14,14)) (v2 := (18,18)) (v3 := (0,0)) (v4 := (8,16)) (v5 := (10,26)) (v6 := (36,28)) (v7 := (25,17)) (v8 := (28,28)) (v9 := (23,31)) (v10 := (21,21)) (v11 := (8,8)) (v12 := (0,0)) (v13 := (8,16)) (v14 := (0,0))
    part_102_0 part_102_1 part_102_2 part_102_3 part_102_4 part_102_5 part_102_6 part_102_7 part_102_8 part_102_9 part_102_10 part_102_11 part_102_12 part_102_13 part_102_14

theorem row_103 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (256,256) := by
  have part_103_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (14,14) := by decide
  have part_103_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (18,10) := by decide
  have part_103_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (7,7) := by decide
  have part_103_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (13,13) := by decide
  have part_103_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (27,35) := by decide
  have part_103_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (3,11) := by decide
  have part_103_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (32,32) := by decide
  have part_103_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (49,41) := by decide
  have part_103_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (29,29) := by decide
  have part_103_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (36,28) := by decide
  have part_103_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (12,12) := by decide
  have part_103_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (3,11) := by decide
  have part_103_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (6,6) := by decide
  have part_103_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (7,7) := by decide
  have part_103_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8832609165328,549717411889248,false⟩)
    (v0 := (14,14)) (v1 := (18,10)) (v2 := (7,7)) (v3 := (13,13)) (v4 := (27,35)) (v5 := (3,11)) (v6 := (32,32)) (v7 := (49,41)) (v8 := (29,29)) (v9 := (36,28)) (v10 := (12,12)) (v11 := (3,11)) (v12 := (6,6)) (v13 := (7,7)) (v14 := (0,0))
    part_103_0 part_103_1 part_103_2 part_103_3 part_103_4 part_103_5 part_103_6 part_103_7 part_103_8 part_103_9 part_103_10 part_103_11 part_103_12 part_103_13 part_103_14

theorem group_12 : total BKWLatinSevenData2.terms12 chunk = (1964,1804) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_96) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_97) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_98) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_99) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_100) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_101) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_102) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_103) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount12
