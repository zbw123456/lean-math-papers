import MathPapers.Combinatorics.BKWLatinSevenCount10

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount11

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_88 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (284,188) := by
  have part_88_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  have part_88_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (14,14) := by decide
  have part_88_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (23,15) := by decide
  have part_88_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (33,25) := by decide
  have part_88_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (35,11) := by decide
  have part_88_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (61,21) := by decide
  have part_88_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  have part_88_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (26,26) := by decide
  have part_88_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (67,43) := by decide
  have part_88_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (9,17) := by decide
  have part_88_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (16,16) := by decide
  have part_88_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  have part_88_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  have part_88_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  have part_88_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219872718864,496942884782176,true⟩)
    (v0 := (0,0)) (v1 := (14,14)) (v2 := (23,15)) (v3 := (33,25)) (v4 := (35,11)) (v5 := (61,21)) (v6 := (0,0)) (v7 := (26,26)) (v8 := (67,43)) (v9 := (9,17)) (v10 := (16,16)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_88_0 part_88_1 part_88_2 part_88_3 part_88_4 part_88_5 part_88_6 part_88_7 part_88_8 part_88_9 part_88_10 part_88_11 part_88_12 part_88_13 part_88_14

theorem row_89 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (244,212) := by
  have part_89_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (0,0) := by decide
  have part_89_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (18,18) := by decide
  have part_89_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (28,28) := by decide
  have part_89_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (34,18) := by decide
  have part_89_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (18,18) := by decide
  have part_89_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (21,5) := by decide
  have part_89_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (5,5) := by decide
  have part_89_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (36,36) := by decide
  have part_89_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (6,6) := by decide
  have part_89_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (20,20) := by decide
  have part_89_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (20,20) := by decide
  have part_89_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (13,13) := by decide
  have part_89_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (12,12) := by decide
  have part_89_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (13,13) := by decide
  have part_89_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322416070800,496737798078304,false⟩)
    (v0 := (0,0)) (v1 := (18,18)) (v2 := (28,28)) (v3 := (34,18)) (v4 := (18,18)) (v5 := (21,5)) (v6 := (5,5)) (v7 := (36,36)) (v8 := (6,6)) (v9 := (20,20)) (v10 := (20,20)) (v11 := (13,13)) (v12 := (12,12)) (v13 := (13,13)) (v14 := (0,0))
    part_89_0 part_89_1 part_89_2 part_89_3 part_89_4 part_89_5 part_89_6 part_89_7 part_89_8 part_89_9 part_89_10 part_89_11 part_89_12 part_89_13 part_89_14

theorem row_90 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (264,200) := by
  have part_90_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (0,0) := by decide
  have part_90_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (19,19) := by decide
  have part_90_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (36,28) := by decide
  have part_90_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (24,16) := by decide
  have part_90_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (44,20) := by decide
  have part_90_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (29,21) := by decide
  have part_90_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (5,5) := by decide
  have part_90_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (49,33) := by decide
  have part_90_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (24,24) := by decide
  have part_90_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (13,13) := by decide
  have part_90_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (21,21) := by decide
  have part_90_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (0,0) := by decide
  have part_90_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (0,0) := by decide
  have part_90_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (0,0) := by decide
  have part_90_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322415046672,496737800126560,true⟩)
    (v0 := (0,0)) (v1 := (19,19)) (v2 := (36,28)) (v3 := (24,16)) (v4 := (44,20)) (v5 := (29,21)) (v6 := (5,5)) (v7 := (49,33)) (v8 := (24,24)) (v9 := (13,13)) (v10 := (21,21)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_90_0 part_90_1 part_90_2 part_90_3 part_90_4 part_90_5 part_90_6 part_90_7 part_90_8 part_90_9 part_90_10 part_90_11 part_90_12 part_90_13 part_90_14

theorem row_91 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (244,212) := by
  have part_91_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (6,6) := by decide
  have part_91_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (14,14) := by decide
  have part_91_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (20,28) := by decide
  have part_91_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (17,17) := by decide
  have part_91_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (30,22) := by decide
  have part_91_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (10,10) := by decide
  have part_91_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (6,6) := by decide
  have part_91_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (35,27) := by decide
  have part_91_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (31,23) := by decide
  have part_91_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (21,21) := by decide
  have part_91_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (20,20) := by decide
  have part_91_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (10,2) := by decide
  have part_91_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (11,3) := by decide
  have part_91_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (13,13) := by decide
  have part_91_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322350542864,496737929134176,false⟩)
    (v0 := (6,6)) (v1 := (14,14)) (v2 := (20,28)) (v3 := (17,17)) (v4 := (30,22)) (v5 := (10,10)) (v6 := (6,6)) (v7 := (35,27)) (v8 := (31,23)) (v9 := (21,21)) (v10 := (20,20)) (v11 := (10,2)) (v12 := (11,3)) (v13 := (13,13)) (v14 := (0,0))
    part_91_0 part_91_1 part_91_2 part_91_3 part_91_4 part_91_5 part_91_6 part_91_7 part_91_8 part_91_9 part_91_10 part_91_11 part_91_12 part_91_13 part_91_14

theorem row_92 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (220,252) := by
  have part_92_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (1,9) := by decide
  have part_92_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (13,13) := by decide
  have part_92_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (17,33) := by decide
  have part_92_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (12,12) := by decide
  have part_92_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (23,31) := by decide
  have part_92_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (19,35) := by decide
  have part_92_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (0,0) := by decide
  have part_92_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (20,28) := by decide
  have part_92_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (59,35) := by decide
  have part_92_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (16,16) := by decide
  have part_92_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (14,14) := by decide
  have part_92_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (7,7) := by decide
  have part_92_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (6,6) := by decide
  have part_92_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (13,13) := by decide
  have part_92_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322084204560,496738461810784,true⟩)
    (v0 := (1,9)) (v1 := (13,13)) (v2 := (17,33)) (v3 := (12,12)) (v4 := (23,31)) (v5 := (19,35)) (v6 := (0,0)) (v7 := (20,28)) (v8 := (59,35)) (v9 := (16,16)) (v10 := (14,14)) (v11 := (7,7)) (v12 := (6,6)) (v13 := (13,13)) (v14 := (0,0))
    part_92_0 part_92_1 part_92_2 part_92_3 part_92_4 part_92_5 part_92_6 part_92_7 part_92_8 part_92_9 part_92_10 part_92_11 part_92_12 part_92_13 part_92_14

theorem row_93 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (252,220) := by
  have part_93_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (0,0) := by decide
  have part_93_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (14,14) := by decide
  have part_93_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (18,18) := by decide
  have part_93_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (11,11) := by decide
  have part_93_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (39,23) := by decide
  have part_93_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (33,17) := by decide
  have part_93_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (0,0) := by decide
  have part_93_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (23,23) := by decide
  have part_93_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (50,34) := by decide
  have part_93_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (22,30) := by decide
  have part_93_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (8,16) := by decide
  have part_93_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (6,6) := by decide
  have part_93_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (14,14) := by decide
  have part_93_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (14,14) := by decide
  have part_93_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219810295824,496943009628256,false⟩)
    (v0 := (0,0)) (v1 := (14,14)) (v2 := (18,18)) (v3 := (11,11)) (v4 := (39,23)) (v5 := (33,17)) (v6 := (0,0)) (v7 := (23,23)) (v8 := (50,34)) (v9 := (22,30)) (v10 := (8,16)) (v11 := (6,6)) (v12 := (14,14)) (v13 := (14,14)) (v14 := (0,0))
    part_93_0 part_93_1 part_93_2 part_93_3 part_93_4 part_93_5 part_93_6 part_93_7 part_93_8 part_93_9 part_93_10 part_93_11 part_93_12 part_93_13 part_93_14

theorem row_94 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (252,220) := by
  have part_94_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (0,0) := by decide
  have part_94_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (18,18) := by decide
  have part_94_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (27,19) := by decide
  have part_94_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (26,26) := by decide
  have part_94_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (24,24) := by decide
  have part_94_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (10,2) := by decide
  have part_94_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (5,5) := by decide
  have part_94_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (37,29) := by decide
  have part_94_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (8,8) := by decide
  have part_94_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (35,27) := by decide
  have part_94_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (28,28) := by decide
  have part_94_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (7,7) := by decide
  have part_94_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (20,20) := by decide
  have part_94_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (7,7) := by decide
  have part_94_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254233464976,496874163289952,true⟩)
    (v0 := (0,0)) (v1 := (18,18)) (v2 := (27,19)) (v3 := (26,26)) (v4 := (24,24)) (v5 := (10,2)) (v6 := (5,5)) (v7 := (37,29)) (v8 := (8,8)) (v9 := (35,27)) (v10 := (28,28)) (v11 := (7,7)) (v12 := (20,20)) (v13 := (7,7)) (v14 := (0,0))
    part_94_0 part_94_1 part_94_2 part_94_3 part_94_4 part_94_5 part_94_6 part_94_7 part_94_8 part_94_9 part_94_10 part_94_11 part_94_12 part_94_13 part_94_14

theorem row_95 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (284,188) := by
  have part_95_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (0,0) := by decide
  have part_95_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (19,19) := by decide
  have part_95_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (30,22) := by decide
  have part_95_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (27,19) := by decide
  have part_95_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (60,28) := by decide
  have part_95_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (20,4) := by decide
  have part_95_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (6,6) := by decide
  have part_95_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (44,28) := by decide
  have part_95_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (33,25) := by decide
  have part_95_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (13,13) := by decide
  have part_95_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (32,24) := by decide
  have part_95_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (0,0) := by decide
  have part_95_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (0,0) := by decide
  have part_95_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (0,0) := by decide
  have part_95_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254232440848,496874165338208,false⟩)
    (v0 := (0,0)) (v1 := (19,19)) (v2 := (30,22)) (v3 := (27,19)) (v4 := (60,28)) (v5 := (20,4)) (v6 := (6,6)) (v7 := (44,28)) (v8 := (33,25)) (v9 := (13,13)) (v10 := (32,24)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_95_0 part_95_1 part_95_2 part_95_3 part_95_4 part_95_5 part_95_6 part_95_7 part_95_8 part_95_9 part_95_10 part_95_11 part_95_12 part_95_13 part_95_14

theorem group_11 : total BKWLatinSevenData2.terms11 chunk = (2044,1692) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_88) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_89) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_90) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_91) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_92) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_93) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_94) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_95) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount11
