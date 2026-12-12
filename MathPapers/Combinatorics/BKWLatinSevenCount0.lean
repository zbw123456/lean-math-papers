import MathPapers.Combinatorics.BKWLatinSevenFirstTable

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount0

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_0 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (232,232) := by
  have part_0_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (0,0) := by decide
  have part_0_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (11,3) := by decide
  have part_0_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (0,0) := by decide
  have part_0_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (0,0) := by decide
  have part_0_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (27,35) := by decide
  have part_0_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (13,13) := by decide
  have part_0_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (21,21) := by decide
  have part_0_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (12,4) := by decide
  have part_0_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (45,37) := by decide
  have part_0_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (7,7) := by decide
  have part_0_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (33,49) := by decide
  have part_0_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (12,12) := by decide
  have part_0_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (21,21) := by decide
  have part_0_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (29,21) := by decide
  have part_0_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩) = (1,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8847641543696,549687347132512,true⟩)
    (v0 := (0,0)) (v1 := (11,3)) (v2 := (0,0)) (v3 := (0,0)) (v4 := (27,35)) (v5 := (13,13)) (v6 := (21,21)) (v7 := (12,4)) (v8 := (45,37)) (v9 := (7,7)) (v10 := (33,49)) (v11 := (12,12)) (v12 := (21,21)) (v13 := (29,21)) (v14 := (1,9))
    part_0_0 part_0_1 part_0_2 part_0_3 part_0_4 part_0_5 part_0_6 part_0_7 part_0_8 part_0_9 part_0_10 part_0_11 part_0_12 part_0_13 part_0_14

theorem row_1 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (264,200) := by
  have part_1_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (7,7) := by decide
  have part_1_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (17,9) := by decide
  have part_1_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (10,2) := by decide
  have part_1_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (0,0) := by decide
  have part_1_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (26,26) := by decide
  have part_1_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (43,35) := by decide
  have part_1_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (41,17) := by decide
  have part_1_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (0,0) := by decide
  have part_1_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (45,37) := by decide
  have part_1_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (0,0) := by decide
  have part_1_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (25,33) := by decide
  have part_1_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (6,6) := by decide
  have part_1_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (12,12) := by decide
  have part_1_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (15,7) := by decide
  have part_1_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩) = (17,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17643792794640,532095044630624,true⟩)
    (v0 := (7,7)) (v1 := (17,9)) (v2 := (10,2)) (v3 := (0,0)) (v4 := (26,26)) (v5 := (43,35)) (v6 := (41,17)) (v7 := (0,0)) (v8 := (45,37)) (v9 := (0,0)) (v10 := (25,33)) (v11 := (6,6)) (v12 := (12,12)) (v13 := (15,7)) (v14 := (17,9))
    part_1_0 part_1_1 part_1_2 part_1_3 part_1_4 part_1_5 part_1_6 part_1_7 part_1_8 part_1_9 part_1_10 part_1_11 part_1_12 part_1_13 part_1_14

theorem row_2 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (244,212) := by
  have part_2_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (0,0) := by decide
  have part_2_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (6,6) := by decide
  have part_2_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (5,5) := by decide
  have part_2_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (0,0) := by decide
  have part_2_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (19,19) := by decide
  have part_2_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (33,17) := by decide
  have part_2_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (25,9) := by decide
  have part_2_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (12,4) := by decide
  have part_2_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (34,34) := by decide
  have part_2_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (13,13) := by decide
  have part_2_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (15,23) := by decide
  have part_2_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (20,12) := by decide
  have part_2_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (18,18) := by decide
  have part_2_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (41,41) := by decide
  have part_2_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩) = (3,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17643730371600,532095169476704,false⟩)
    (v0 := (0,0)) (v1 := (6,6)) (v2 := (5,5)) (v3 := (0,0)) (v4 := (19,19)) (v5 := (33,17)) (v6 := (25,9)) (v7 := (12,4)) (v8 := (34,34)) (v9 := (13,13)) (v10 := (15,23)) (v11 := (20,12)) (v12 := (18,18)) (v13 := (41,41)) (v14 := (3,11))
    part_2_0 part_2_1 part_2_2 part_2_3 part_2_4 part_2_5 part_2_6 part_2_7 part_2_8 part_2_9 part_2_10 part_2_11 part_2_12 part_2_13 part_2_14

theorem row_3 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (252,220) := by
  have part_3_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (6,6) := by decide
  have part_3_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (13,13) := by decide
  have part_3_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (24,16) := by decide
  have part_3_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (0,0) := by decide
  have part_3_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (49,41) := by decide
  have part_3_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (15,15) := by decide
  have part_3_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (30,22) := by decide
  have part_3_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (10,10) := by decide
  have part_3_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (23,23) := by decide
  have part_3_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (0,0) := by decide
  have part_3_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (34,34) := by decide
  have part_3_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (5,5) := by decide
  have part_3_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (15,23) := by decide
  have part_3_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (11,3) := by decide
  have part_3_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩) = (17,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17678152516624,532026325186656,false⟩)
    (v0 := (6,6)) (v1 := (13,13)) (v2 := (24,16)) (v3 := (0,0)) (v4 := (49,41)) (v5 := (15,15)) (v6 := (30,22)) (v7 := (10,10)) (v8 := (23,23)) (v9 := (0,0)) (v10 := (34,34)) (v11 := (5,5)) (v12 := (15,23)) (v13 := (11,3)) (v14 := (17,9))
    part_3_0 part_3_1 part_3_2 part_3_3 part_3_4 part_3_5 part_3_6 part_3_7 part_3_8 part_3_9 part_3_10 part_3_11 part_3_12 part_3_13 part_3_14

theorem row_4 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (252,220) := by
  have part_4_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (0,0) := by decide
  have part_4_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (0,0) := by decide
  have part_4_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (26,10) := by decide
  have part_4_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (0,0) := by decide
  have part_4_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (34,34) := by decide
  have part_4_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (10,2) := by decide
  have part_4_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (22,14) := by decide
  have part_4_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (13,13) := by decide
  have part_4_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (23,23) := by decide
  have part_4_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (18,18) := by decide
  have part_4_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (23,23) := by decide
  have part_4_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (33,17) := by decide
  have part_4_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (16,32) := by decide
  have part_4_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (28,28) := by decide
  have part_4_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩) = (6,6) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17678088012816,532026454194272,true⟩)
    (v0 := (0,0)) (v1 := (0,0)) (v2 := (26,10)) (v3 := (0,0)) (v4 := (34,34)) (v5 := (10,2)) (v6 := (22,14)) (v7 := (13,13)) (v8 := (23,23)) (v9 := (18,18)) (v10 := (23,23)) (v11 := (33,17)) (v12 := (16,32)) (v13 := (28,28)) (v14 := (6,6))
    part_4_0 part_4_1 part_4_2 part_4_3 part_4_4 part_4_5 part_4_6 part_4_7 part_4_8 part_4_9 part_4_10 part_4_11 part_4_12 part_4_13 part_4_14

theorem row_5 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (248,248) := by
  have part_5_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (7,7) := by decide
  have part_5_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (21,21) := by decide
  have part_5_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (6,6) := by decide
  have part_5_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (18,18) := by decide
  have part_5_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (16,24) := by decide
  have part_5_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (9,17) := by decide
  have part_5_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (20,20) := by decide
  have part_5_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (19,19) := by decide
  have part_5_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (14,14) := by decide
  have part_5_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (14,14) := by decide
  have part_5_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (28,20) := by decide
  have part_5_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (27,11) := by decide
  have part_5_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (16,24) := by decide
  have part_5_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (26,26) := by decide
  have part_5_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩) = (7,7) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17661308699664,532060012820576,false⟩)
    (v0 := (7,7)) (v1 := (21,21)) (v2 := (6,6)) (v3 := (18,18)) (v4 := (16,24)) (v5 := (9,17)) (v6 := (20,20)) (v7 := (19,19)) (v8 := (14,14)) (v9 := (14,14)) (v10 := (28,20)) (v11 := (27,11)) (v12 := (16,24)) (v13 := (26,26)) (v14 := (7,7))
    part_5_0 part_5_1 part_5_2 part_5_3 part_5_4 part_5_5 part_5_6 part_5_7 part_5_8 part_5_9 part_5_10 part_5_11 part_5_12 part_5_13 part_5_14

theorem row_6 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (252,220) := by
  have part_6_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (9,17) := by decide
  have part_6_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (20,20) := by decide
  have part_6_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (5,5) := by decide
  have part_6_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (13,13) := by decide
  have part_6_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (13,13) := by decide
  have part_6_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (17,25) := by decide
  have part_6_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (24,16) := by decide
  have part_6_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (22,14) := by decide
  have part_6_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (17,9) := by decide
  have part_6_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (19,11) := by decide
  have part_6_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (33,17) := by decide
  have part_6_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (19,19) := by decide
  have part_6_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (6,6) := by decide
  have part_6_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (35,35) := by decide
  have part_6_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17627217396752,532128195426400,true⟩)
    (v0 := (9,17)) (v1 := (20,20)) (v2 := (5,5)) (v3 := (13,13)) (v4 := (13,13)) (v5 := (17,25)) (v6 := (24,16)) (v7 := (22,14)) (v8 := (17,9)) (v9 := (19,11)) (v10 := (33,17)) (v11 := (19,19)) (v12 := (6,6)) (v13 := (35,35)) (v14 := (0,0))
    part_6_0 part_6_1 part_6_2 part_6_3 part_6_4 part_6_5 part_6_6 part_6_7 part_6_8 part_6_9 part_6_10 part_6_11 part_6_12 part_6_13 part_6_14

theorem row_7 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (232,232) := by
  have part_7_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (11,11) := by decide
  have part_7_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (5,5) := by decide
  have part_7_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (6,6) := by decide
  have part_7_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (0,0) := by decide
  have part_7_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (52,44) := by decide
  have part_7_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (11,11) := by decide
  have part_7_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (31,23) := by decide
  have part_7_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (10,10) := by decide
  have part_7_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (33,33) := by decide
  have part_7_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (0,0) := by decide
  have part_7_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (33,33) := by decide
  have part_7_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (12,12) := by decide
  have part_7_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (15,23) := by decide
  have part_7_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (6,6) := by decide
  have part_7_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩) = (7,15) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8950778971152,549481072277600,true⟩)
    (v0 := (11,11)) (v1 := (5,5)) (v2 := (6,6)) (v3 := (0,0)) (v4 := (52,44)) (v5 := (11,11)) (v6 := (31,23)) (v7 := (10,10)) (v8 := (33,33)) (v9 := (0,0)) (v10 := (33,33)) (v11 := (12,12)) (v12 := (15,23)) (v13 := (6,6)) (v14 := (7,15))
    part_7_0 part_7_1 part_7_2 part_7_3 part_7_4 part_7_5 part_7_6 part_7_7 part_7_8 part_7_9 part_7_10 part_7_11 part_7_12 part_7_13 part_7_14

theorem group_0 : total BKWLatinSevenData2.terms0 chunk = (1976,1784) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_0) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_1) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_2) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_3) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_4) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_5) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_6) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_7) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount0
