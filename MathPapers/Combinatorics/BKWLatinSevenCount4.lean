import MathPapers.Combinatorics.BKWLatinSevenCount3

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount4

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_32 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (264,200) := by
  have part_32_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (12,12) := by decide
  have part_32_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (12,12) := by decide
  have part_32_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (14,14) := by decide
  have part_32_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (0,0) := by decide
  have part_32_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (7,7) := by decide
  have part_32_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (7,7) := by decide
  have part_32_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (39,23) := by decide
  have part_32_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (5,5) := by decide
  have part_32_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (12,12) := by decide
  have part_32_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (30,30) := by decide
  have part_32_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (36,20) := by decide
  have part_32_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (66,34) := by decide
  have part_32_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (6,6) := by decide
  have part_32_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (12,12) := by decide
  have part_32_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩) = (6,6) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072179413136,549238271393632,true⟩)
    (v0 := (12,12)) (v1 := (12,12)) (v2 := (14,14)) (v3 := (0,0)) (v4 := (7,7)) (v5 := (7,7)) (v6 := (39,23)) (v7 := (5,5)) (v8 := (12,12)) (v9 := (30,30)) (v10 := (36,20)) (v11 := (66,34)) (v12 := (6,6)) (v13 := (12,12)) (v14 := (6,6))
    part_32_0 part_32_1 part_32_2 part_32_3 part_32_4 part_32_5 part_32_6 part_32_7 part_32_8 part_32_9 part_32_10 part_32_11 part_32_12 part_32_13 part_32_14

theorem row_33 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (252,220) := by
  have part_33_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (36,28) := by decide
  have part_33_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (0,0) := by decide
  have part_33_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (21,21) := by decide
  have part_33_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (0,0) := by decide
  have part_33_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (0,0) := by decide
  have part_33_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (19,11) := by decide
  have part_33_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (6,6) := by decide
  have part_33_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (7,7) := by decide
  have part_33_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (13,13) := by decide
  have part_33_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (21,21) := by decide
  have part_33_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (30,22) := by decide
  have part_33_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (48,40) := by decide
  have part_33_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (14,14) := by decide
  have part_33_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (23,23) := by decide
  have part_33_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072178909200,549238272401504,false⟩)
    (v0 := (36,28)) (v1 := (0,0)) (v2 := (21,21)) (v3 := (0,0)) (v4 := (0,0)) (v5 := (19,11)) (v6 := (6,6)) (v7 := (7,7)) (v8 := (13,13)) (v9 := (21,21)) (v10 := (30,22)) (v11 := (48,40)) (v12 := (14,14)) (v13 := (23,23)) (v14 := (14,14))
    part_33_0 part_33_1 part_33_2 part_33_3 part_33_4 part_33_5 part_33_6 part_33_7 part_33_8 part_33_9 part_33_10 part_33_11 part_33_12 part_33_13 part_33_14

theorem row_34 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (264,200) := by
  have part_34_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (52,36) := by decide
  have part_34_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (0,0) := by decide
  have part_34_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (19,19) := by decide
  have part_34_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (25,9) := by decide
  have part_34_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (0,0) := by decide
  have part_34_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (27,11) := by decide
  have part_34_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (11,11) := by decide
  have part_34_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (28,12) := by decide
  have part_34_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (13,13) := by decide
  have part_34_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (18,18) := by decide
  have part_34_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (12,12) := by decide
  have part_34_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (20,20) := by decide
  have part_34_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (14,14) := by decide
  have part_34_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (12,12) := by decide
  have part_34_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩) = (13,13) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9072047820816,549238534578272,true⟩)
    (v0 := (52,36)) (v1 := (0,0)) (v2 := (19,19)) (v3 := (25,9)) (v4 := (0,0)) (v5 := (27,11)) (v6 := (11,11)) (v7 := (28,12)) (v8 := (13,13)) (v9 := (18,18)) (v10 := (12,12)) (v11 := (20,20)) (v12 := (14,14)) (v13 := (12,12)) (v14 := (13,13))
    part_34_0 part_34_1 part_34_2 part_34_3 part_34_4 part_34_5 part_34_6 part_34_7 part_34_8 part_34_9 part_34_10 part_34_11 part_34_12 part_34_13 part_34_14

theorem row_35 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (220,252) := by
  have part_35_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (44,36) := by decide
  have part_35_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (0,0) := by decide
  have part_35_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (23,39) := by decide
  have part_35_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (8,8) := by decide
  have part_35_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (0,0) := by decide
  have part_35_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (24,16) := by decide
  have part_35_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (8,16) := by decide
  have part_35_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (19,19) := by decide
  have part_35_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (11,11) := by decide
  have part_35_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (20,20) := by decide
  have part_35_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (23,15) := by decide
  have part_35_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (12,28) := by decide
  have part_35_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (9,17) := by decide
  have part_35_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (7,15) := by decide
  have part_35_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩) = (12,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9071248805904,549240132608096,false⟩)
    (v0 := (44,36)) (v1 := (0,0)) (v2 := (23,39)) (v3 := (8,8)) (v4 := (0,0)) (v5 := (24,16)) (v6 := (8,16)) (v7 := (19,19)) (v8 := (11,11)) (v9 := (20,20)) (v10 := (23,15)) (v11 := (12,28)) (v12 := (9,17)) (v13 := (7,15)) (v14 := (12,12))
    part_35_0 part_35_1 part_35_2 part_35_3 part_35_4 part_35_5 part_35_6 part_35_7 part_35_8 part_35_9 part_35_10 part_35_11 part_35_12 part_35_13 part_35_14

theorem row_36 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (252,220) := by
  have part_36_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (28,20) := by decide
  have part_36_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (0,0) := by decide
  have part_36_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (14,14) := by decide
  have part_36_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (18,26) := by decide
  have part_36_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (7,7) := by decide
  have part_36_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (17,9) := by decide
  have part_36_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (6,6) := by decide
  have part_36_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (42,42) := by decide
  have part_36_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (17,9) := by decide
  have part_36_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (33,17) := by decide
  have part_36_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (10,18) := by decide
  have part_36_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (11,3) := by decide
  have part_36_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (21,29) := by decide
  have part_36_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (11,3) := by decide
  have part_36_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩) = (17,17) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8832609685520,549717410848864,true⟩)
    (v0 := (28,20)) (v1 := (0,0)) (v2 := (14,14)) (v3 := (18,26)) (v4 := (7,7)) (v5 := (17,9)) (v6 := (6,6)) (v7 := (42,42)) (v8 := (17,9)) (v9 := (33,17)) (v10 := (10,18)) (v11 := (11,3)) (v12 := (21,29)) (v13 := (11,3)) (v14 := (17,17))
    part_36_0 part_36_1 part_36_2 part_36_3 part_36_4 part_36_5 part_36_6 part_36_7 part_36_8 part_36_9 part_36_10 part_36_11 part_36_12 part_36_13 part_36_14

theorem row_37 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (256,256) := by
  have part_37_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (12,12) := by decide
  have part_37_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (15,15) := by decide
  have part_37_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (11,19) := by decide
  have part_37_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (30,22) := by decide
  have part_37_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (7,7) := by decide
  have part_37_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (43,51) := by decide
  have part_37_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (28,12) := by decide
  have part_37_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (12,12) := by decide
  have part_37_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (20,20) := by decide
  have part_37_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (8,8) := by decide
  have part_37_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (18,26) := by decide
  have part_37_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (22,14) := by decide
  have part_37_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (6,6) := by decide
  have part_37_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (14,14) := by decide
  have part_37_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩) = (10,18) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17884310962320,531614008295264,false⟩)
    (v0 := (12,12)) (v1 := (15,15)) (v2 := (11,19)) (v3 := (30,22)) (v4 := (7,7)) (v5 := (43,51)) (v6 := (28,12)) (v7 := (12,12)) (v8 := (20,20)) (v9 := (8,8)) (v10 := (18,26)) (v11 := (22,14)) (v12 := (6,6)) (v13 := (14,14)) (v14 := (10,18))
    part_37_0 part_37_1 part_37_2 part_37_3 part_37_4 part_37_5 part_37_6 part_37_7 part_37_8 part_37_9 part_37_10 part_37_11 part_37_12 part_37_13 part_37_14

theorem row_38 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (212,244) := by
  have part_38_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (0,0) := by decide
  have part_38_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (6,6) := by decide
  have part_38_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (13,13) := by decide
  have part_38_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (0,0) := by decide
  have part_38_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (7,7) := by decide
  have part_38_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (22,38) := by decide
  have part_38_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (28,12) := by decide
  have part_38_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (16,16) := by decide
  have part_38_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (12,12) := by decide
  have part_38_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (23,39) := by decide
  have part_38_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (12,12) := by decide
  have part_38_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (42,42) := by decide
  have part_38_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (14,14) := by decide
  have part_38_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (15,23) := by decide
  have part_38_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩) = (2,10) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17884248539280,531614133141344,true⟩)
    (v0 := (0,0)) (v1 := (6,6)) (v2 := (13,13)) (v3 := (0,0)) (v4 := (7,7)) (v5 := (22,38)) (v6 := (28,12)) (v7 := (16,16)) (v8 := (12,12)) (v9 := (23,39)) (v10 := (12,12)) (v11 := (42,42)) (v12 := (14,14)) (v13 := (15,23)) (v14 := (2,10))
    part_38_0 part_38_1 part_38_2 part_38_3 part_38_4 part_38_5 part_38_6 part_38_7 part_38_8 part_38_9 part_38_10 part_38_11 part_38_12 part_38_13 part_38_14

theorem row_39 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (220,252) := by
  have part_39_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (15,7) := by decide
  have part_39_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (11,3) := by decide
  have part_39_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (0,0) := by decide
  have part_39_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (11,27) := by decide
  have part_39_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (0,0) := by decide
  have part_39_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (10,18) := by decide
  have part_39_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (10,2) := by decide
  have part_39_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (18,18) := by decide
  have part_39_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (8,16) := by decide
  have part_39_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (32,32) := by decide
  have part_39_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (17,17) := by decide
  have part_39_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (38,46) := by decide
  have part_39_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (10,18) := by decide
  have part_39_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (34,42) := by decide
  have part_39_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩) = (6,6) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17884248035344,531614134149216,false⟩)
    (v0 := (15,7)) (v1 := (11,3)) (v2 := (0,0)) (v3 := (11,27)) (v4 := (0,0)) (v5 := (10,18)) (v6 := (10,2)) (v7 := (18,18)) (v8 := (8,16)) (v9 := (32,32)) (v10 := (17,17)) (v11 := (38,46)) (v12 := (10,18)) (v13 := (34,42)) (v14 := (6,6))
    part_39_0 part_39_1 part_39_2 part_39_3 part_39_4 part_39_5 part_39_6 part_39_7 part_39_8 part_39_9 part_39_10 part_39_11 part_39_12 part_39_13 part_39_14

theorem group_4 : total BKWLatinSevenData2.terms4 chunk = (1940,1844) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_32) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_33) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_34) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_35) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_36) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_37) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_38) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_39) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount4
