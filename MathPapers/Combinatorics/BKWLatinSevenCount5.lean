import MathPapers.Combinatorics.BKWLatinSevenCount4

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount5

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_40 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (252,220) := by
  have part_40_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (19,11) := by decide
  have part_40_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (10,2) := by decide
  have part_40_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (0,0) := by decide
  have part_40_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (18,18) := by decide
  have part_40_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (0,0) := by decide
  have part_40_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (15,23) := by decide
  have part_40_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (11,3) := by decide
  have part_40_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (14,14) := by decide
  have part_40_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (21,21) := by decide
  have part_40_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (34,18) := by decide
  have part_40_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (16,16) := by decide
  have part_40_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (38,30) := by decide
  have part_40_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (8,16) := by decide
  have part_40_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (32,40) := by decide
  have part_40_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩) = (16,8) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17884245954576,531614138310752,true⟩)
    (v0 := (19,11)) (v1 := (10,2)) (v2 := (0,0)) (v3 := (18,18)) (v4 := (0,0)) (v5 := (15,23)) (v6 := (11,3)) (v7 := (14,14)) (v8 := (21,21)) (v9 := (34,18)) (v10 := (16,16)) (v11 := (38,30)) (v12 := (8,16)) (v13 := (32,40)) (v14 := (16,8))
    part_40_0 part_40_1 part_40_2 part_40_3 part_40_4 part_40_5 part_40_6 part_40_7 part_40_8 part_40_9 part_40_10 part_40_11 part_40_12 part_40_13 part_40_14

theorem row_41 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (252,220) := by
  have part_41_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (38,30) := by decide
  have part_41_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (0,0) := by decide
  have part_41_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (21,29) := by decide
  have part_41_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (12,12) := by decide
  have part_41_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (0,0) := by decide
  have part_41_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (7,7) := by decide
  have part_41_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (12,4) := by decide
  have part_41_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (7,7) := by decide
  have part_41_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (15,7) := by decide
  have part_41_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (27,11) := by decide
  have part_41_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (26,10) := by decide
  have part_41_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (40,24) := by decide
  have part_41_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (5,5) := by decide
  have part_41_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (30,62) := by decide
  have part_41_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩) = (12,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867466641424,531647696937056,false⟩)
    (v0 := (38,30)) (v1 := (0,0)) (v2 := (21,29)) (v3 := (12,12)) (v4 := (0,0)) (v5 := (7,7)) (v6 := (12,4)) (v7 := (7,7)) (v8 := (15,7)) (v9 := (27,11)) (v10 := (26,10)) (v11 := (40,24)) (v12 := (5,5)) (v13 := (30,62)) (v14 := (12,12))
    part_41_0 part_41_1 part_41_2 part_41_3 part_41_4 part_41_5 part_41_6 part_41_7 part_41_8 part_41_9 part_41_10 part_41_11 part_41_12 part_41_13 part_41_14

theorem row_42 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (284,188) := by
  have part_42_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (19,19) := by decide
  have part_42_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (18,26) := by decide
  have part_42_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (12,12) := by decide
  have part_42_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (19,19) := by decide
  have part_42_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (0,0) := by decide
  have part_42_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (7,7) := by decide
  have part_42_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (0,0) := by decide
  have part_42_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (32,16) := by decide
  have part_42_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (17,9) := by decide
  have part_42_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (26,10) := by decide
  have part_42_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (44,12) := by decide
  have part_42_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (20,12) := by decide
  have part_42_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (36,28) := by decide
  have part_42_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (10,2) := by decide
  have part_42_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩) = (24,16) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17628827521040,532124975177824,true⟩)
    (v0 := (19,19)) (v1 := (18,26)) (v2 := (12,12)) (v3 := (19,19)) (v4 := (0,0)) (v5 := (7,7)) (v6 := (0,0)) (v7 := (32,16)) (v8 := (17,9)) (v9 := (26,10)) (v10 := (44,12)) (v11 := (20,12)) (v12 := (36,28)) (v13 := (10,2)) (v14 := (24,16))
    part_42_0 part_42_1 part_42_2 part_42_3 part_42_4 part_42_5 part_42_6 part_42_7 part_42_8 part_42_9 part_42_10 part_42_11 part_42_12 part_42_13 part_42_14

theorem row_43 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (244,212) := by
  have part_43_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (18,18) := by decide
  have part_43_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (10,10) := by decide
  have part_43_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (17,9) := by decide
  have part_43_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (8,8) := by decide
  have part_43_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (6,6) := by decide
  have part_43_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (15,15) := by decide
  have part_43_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (32,16) := by decide
  have part_43_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (6,6) := by decide
  have part_43_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (10,10) := by decide
  have part_43_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (25,33) := by decide
  have part_43_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (24,16) := by decide
  have part_43_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (41,33) := by decide
  have part_43_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (14,14) := by decide
  have part_43_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (18,18) := by decide
  have part_43_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867735564432,531647159091040,false⟩)
    (v0 := (18,18)) (v1 := (10,10)) (v2 := (17,9)) (v3 := (8,8)) (v4 := (6,6)) (v5 := (15,15)) (v6 := (32,16)) (v7 := (6,6)) (v8 := (10,10)) (v9 := (25,33)) (v10 := (24,16)) (v11 := (41,33)) (v12 := (14,14)) (v13 := (18,18)) (v14 := (0,0))
    part_43_0 part_43_1 part_43_2 part_43_3 part_43_4 part_43_5 part_43_6 part_43_7 part_43_8 part_43_9 part_43_10 part_43_11 part_43_12 part_43_13 part_43_14

theorem row_44 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (264,200) := by
  have part_44_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (41,33) := by decide
  have part_44_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (0,0) := by decide
  have part_44_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (24,16) := by decide
  have part_44_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (10,2) := by decide
  have part_44_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (0,0) := by decide
  have part_44_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (18,10) := by decide
  have part_44_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (5,5) := by decide
  have part_44_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (7,7) := by decide
  have part_44_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (17,9) := by decide
  have part_44_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (26,18) := by decide
  have part_44_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (25,9) := by decide
  have part_44_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (38,30) := by decide
  have part_44_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (18,18) := by decide
  have part_44_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (30,38) := by decide
  have part_44_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩) = (5,5) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867735060496,531647160098912,true⟩)
    (v0 := (41,33)) (v1 := (0,0)) (v2 := (24,16)) (v3 := (10,2)) (v4 := (0,0)) (v5 := (18,10)) (v6 := (5,5)) (v7 := (7,7)) (v8 := (17,9)) (v9 := (26,18)) (v10 := (25,9)) (v11 := (38,30)) (v12 := (18,18)) (v13 := (30,38)) (v14 := (5,5))
    part_44_0 part_44_1 part_44_2 part_44_3 part_44_4 part_44_5 part_44_6 part_44_7 part_44_8 part_44_9 part_44_10 part_44_11 part_44_12 part_44_13 part_44_14

theorem row_45 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (244,212) := by
  have part_45_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (44,28) := by decide
  have part_45_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (7,7) := by decide
  have part_45_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (19,19) := by decide
  have part_45_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (28,12) := by decide
  have part_45_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (0,0) := by decide
  have part_45_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (36,20) := by decide
  have part_45_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (6,6) := by decide
  have part_45_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (12,12) := by decide
  have part_45_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (13,13) := by decide
  have part_45_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (10,10) := by decide
  have part_45_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (14,14) := by decide
  have part_45_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (20,20) := by decide
  have part_45_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (13,13) := by decide
  have part_45_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (14,30) := by decide
  have part_45_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩) = (8,8) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867603972112,531647422275680,false⟩)
    (v0 := (44,28)) (v1 := (7,7)) (v2 := (19,19)) (v3 := (28,12)) (v4 := (0,0)) (v5 := (36,20)) (v6 := (6,6)) (v7 := (12,12)) (v8 := (13,13)) (v9 := (10,10)) (v10 := (14,14)) (v11 := (20,20)) (v12 := (13,13)) (v13 := (14,30)) (v14 := (8,8))
    part_45_0 part_45_1 part_45_2 part_45_3 part_45_4 part_45_5 part_45_6 part_45_7 part_45_8 part_45_9 part_45_10 part_45_11 part_45_12 part_45_13 part_45_14

theorem row_46 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (220,252) := by
  have part_46_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (38,30) := by decide
  have part_46_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (7,7) := by decide
  have part_46_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (13,29) := by decide
  have part_46_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (13,29) := by decide
  have part_46_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (0,0) := by decide
  have part_46_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (25,17) := by decide
  have part_46_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (6,6) := by decide
  have part_46_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (20,12) := by decide
  have part_46_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (12,12) := by decide
  have part_46_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (11,11) := by decide
  have part_46_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (18,10) := by decide
  have part_46_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (21,21) := by decide
  have part_46_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (6,6) := by decide
  have part_46_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (16,48) := by decide
  have part_46_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867337633808,531647954952288,true⟩)
    (v0 := (38,30)) (v1 := (7,7)) (v2 := (13,29)) (v3 := (13,29)) (v4 := (0,0)) (v5 := (25,17)) (v6 := (6,6)) (v7 := (20,12)) (v8 := (12,12)) (v9 := (11,11)) (v10 := (18,10)) (v11 := (21,21)) (v12 := (6,6)) (v13 := (16,48)) (v14 := (14,14))
    part_46_0 part_46_1 part_46_2 part_46_3 part_46_4 part_46_5 part_46_6 part_46_7 part_46_8 part_46_9 part_46_10 part_46_11 part_46_12 part_46_13 part_46_14

theorem row_47 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (252,220) := by
  have part_47_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (30,22) := by decide
  have part_47_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (26,42) := by decide
  have part_47_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (14,14) := by decide
  have part_47_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (24,40) := by decide
  have part_47_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (6,6) := by decide
  have part_47_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (10,2) := by decide
  have part_47_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (5,5) := by decide
  have part_47_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (28,20) := by decide
  have part_47_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (17,9) := by decide
  have part_47_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (28,12) := by decide
  have part_47_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (7,7) := by decide
  have part_47_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (16,8) := by decide
  have part_47_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (19,19) := by decide
  have part_47_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (11,3) := by decide
  have part_47_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩) = (11,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17628698513424,532125233193056,false⟩)
    (v0 := (30,22)) (v1 := (26,42)) (v2 := (14,14)) (v3 := (24,40)) (v4 := (6,6)) (v5 := (10,2)) (v6 := (5,5)) (v7 := (28,20)) (v8 := (17,9)) (v9 := (28,12)) (v10 := (7,7)) (v11 := (16,8)) (v12 := (19,19)) (v13 := (11,3)) (v14 := (11,11))
    part_47_0 part_47_1 part_47_2 part_47_3 part_47_4 part_47_5 part_47_6 part_47_7 part_47_8 part_47_9 part_47_10 part_47_11 part_47_12 part_47_13 part_47_14

theorem group_5 : total BKWLatinSevenData2.terms5 chunk = (2012,1724) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_40) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_41) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_42) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_43) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_44) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_45) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_46) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_47) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount5
