import MathPapers.Combinatorics.BKWLatinSevenCount9

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount10

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_80 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (252,220) := by
  have part_80_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (50,42) := by decide
  have part_80_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (26,26) := by decide
  have part_80_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (36,20) := by decide
  have part_80_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (21,21) := by decide
  have part_80_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (13,13) := by decide
  have part_80_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (37,45) := by decide
  have part_80_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (20,20) := by decide
  have part_80_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (0,0) := by decide
  have part_80_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (0,0) := by decide
  have part_80_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (17,9) := by decide
  have part_80_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (0,0) := by decide
  have part_80_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (7,7) := by decide
  have part_80_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (6,6) := by decide
  have part_80_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (19,11) := by decide
  have part_80_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141012911546384,285356807127136,true⟩)
    (v0 := (50,42)) (v1 := (26,26)) (v2 := (36,20)) (v3 := (21,21)) (v4 := (13,13)) (v5 := (37,45)) (v6 := (20,20)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (17,9)) (v10 := (0,0)) (v11 := (7,7)) (v12 := (6,6)) (v13 := (19,11)) (v14 := (0,0))
    part_80_0 part_80_1 part_80_2 part_80_3 part_80_4 part_80_5 part_80_6 part_80_7 part_80_8 part_80_9 part_80_10 part_80_11 part_80_12 part_80_13 part_80_14

theorem row_81 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (232,232) := by
  have part_81_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (24,24) := by decide
  have part_81_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (27,35) := by decide
  have part_81_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (44,28) := by decide
  have part_81_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (26,34) := by decide
  have part_81_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (22,14) := by decide
  have part_81_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (0,0) := by decide
  have part_81_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (21,29) := by decide
  have part_81_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (0,0) := by decide
  have part_81_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (0,0) := by decide
  have part_81_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (0,0) := by decide
  have part_81_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (0,0) := by decide
  have part_81_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (14,14) := by decide
  have part_81_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (27,27) := by decide
  have part_81_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (7,7) := by decide
  have part_81_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩) = (20,20) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140808364753040,285765900713824,true⟩)
    (v0 := (24,24)) (v1 := (27,35)) (v2 := (44,28)) (v3 := (26,34)) (v4 := (22,14)) (v5 := (0,0)) (v6 := (21,29)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (14,14)) (v12 := (27,27)) (v13 := (7,7)) (v14 := (20,20))
    part_81_0 part_81_1 part_81_2 part_81_3 part_81_4 part_81_5 part_81_6 part_81_7 part_81_8 part_81_9 part_81_10 part_81_11 part_81_12 part_81_13 part_81_14

theorem row_82 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (252,220) := by
  have part_82_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (32,24) := by decide
  have part_82_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (34,26) := by decide
  have part_82_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (45,29) := by decide
  have part_82_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (37,29) := by decide
  have part_82_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (29,29) := by decide
  have part_82_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (11,19) := by decide
  have part_82_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (25,33) := by decide
  have part_82_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (0,0) := by decide
  have part_82_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (0,0) := by decide
  have part_82_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (15,7) := by decide
  have part_82_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (0,0) := by decide
  have part_82_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (9,1) := by decide
  have part_82_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (8,16) := by decide
  have part_82_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (7,7) := by decide
  have part_82_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140808363728912,285765902762080,false⟩)
    (v0 := (32,24)) (v1 := (34,26)) (v2 := (45,29)) (v3 := (37,29)) (v4 := (29,29)) (v5 := (11,19)) (v6 := (25,33)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (15,7)) (v10 := (0,0)) (v11 := (9,1)) (v12 := (8,16)) (v13 := (7,7)) (v14 := (0,0))
    part_82_0 part_82_1 part_82_2 part_82_3 part_82_4 part_82_5 part_82_6 part_82_7 part_82_8 part_82_9 part_82_10 part_82_11 part_82_12 part_82_13 part_82_14

theorem row_83 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (264,200) := by
  have part_83_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (22,22) := by decide
  have part_83_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (39,23) := by decide
  have part_83_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (36,20) := by decide
  have part_83_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (23,23) := by decide
  have part_83_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (11,11) := by decide
  have part_83_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (0,0) := by decide
  have part_83_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (19,19) := by decide
  have part_83_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (0,0) := by decide
  have part_83_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (0,0) := by decide
  have part_83_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (16,16) := by decide
  have part_83_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (0,0) := by decide
  have part_83_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (53,21) := by decide
  have part_83_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (26,26) := by decide
  have part_83_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (0,0) := by decide
  have part_83_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩) = (19,19) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140877209043088,285628212133728,true⟩)
    (v0 := (22,22)) (v1 := (39,23)) (v2 := (36,20)) (v3 := (23,23)) (v4 := (11,11)) (v5 := (0,0)) (v6 := (19,19)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (16,16)) (v10 := (0,0)) (v11 := (53,21)) (v12 := (26,26)) (v13 := (0,0)) (v14 := (19,19))
    part_83_0 part_83_1 part_83_2 part_83_3 part_83_4 part_83_5 part_83_6 part_83_7 part_83_8 part_83_9 part_83_10 part_83_11 part_83_12 part_83_13 part_83_14

theorem row_84 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (244,212) := by
  have part_84_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (40,32) := by decide
  have part_84_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (31,31) := by decide
  have part_84_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (48,32) := by decide
  have part_84_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (28,28) := by decide
  have part_84_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (22,14) := by decide
  have part_84_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (0,0) := by decide
  have part_84_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (17,17) := by decide
  have part_84_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (0,0) := by decide
  have part_84_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (0,0) := by decide
  have part_84_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (0,0) := by decide
  have part_84_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (0,0) := by decide
  have part_84_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (19,19) := by decide
  have part_84_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (19,19) := by decide
  have part_84_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (7,7) := by decide
  have part_84_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩) = (13,13) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140877080035472,285628470148960,false⟩)
    (v0 := (40,32)) (v1 := (31,31)) (v2 := (48,32)) (v3 := (28,28)) (v4 := (22,14)) (v5 := (0,0)) (v6 := (17,17)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (19,19)) (v12 := (19,19)) (v13 := (7,7)) (v14 := (13,13))
    part_84_0 part_84_1 part_84_2 part_84_3 part_84_4 part_84_5 part_84_6 part_84_7 part_84_8 part_84_9 part_84_10 part_84_11 part_84_12 part_84_13 part_84_14

theorem row_85 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (220,252) := by
  have part_85_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (36,44) := by decide
  have part_85_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (31,31) := by decide
  have part_85_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (35,27) := by decide
  have part_85_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (26,42) := by decide
  have part_85_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (23,23) := by decide
  have part_85_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (8,8) := by decide
  have part_85_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (22,22) := by decide
  have part_85_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (0,0) := by decide
  have part_85_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (0,0) := by decide
  have part_85_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (12,20) := by decide
  have part_85_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (0,0) := by decide
  have part_85_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (9,17) := by decide
  have part_85_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (12,12) := by decide
  have part_85_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (6,6) := by decide
  have part_85_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140877079011344,285628472197216,true⟩)
    (v0 := (36,44)) (v1 := (31,31)) (v2 := (35,27)) (v3 := (26,42)) (v4 := (23,23)) (v5 := (8,8)) (v6 := (22,22)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (12,20)) (v10 := (0,0)) (v11 := (9,17)) (v12 := (12,12)) (v13 := (6,6)) (v14 := (0,0))
    part_85_0 part_85_1 part_85_2 part_85_3 part_85_4 part_85_5 part_85_6 part_85_7 part_85_8 part_85_9 part_85_10 part_85_11 part_85_12 part_85_13 part_85_14

theorem row_86 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (212,244) := by
  have part_86_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (37,37) := by decide
  have part_86_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (29,29) := by decide
  have part_86_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (25,25) := by decide
  have part_86_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (29,45) := by decide
  have part_86_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (13,21) := by decide
  have part_86_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (7,7) := by decide
  have part_86_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (23,23) := by decide
  have part_86_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (0,0) := by decide
  have part_86_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (0,0) := by decide
  have part_86_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (17,25) := by decide
  have part_86_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (0,0) := by decide
  have part_86_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (14,14) := by decide
  have part_86_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (11,11) := by decide
  have part_86_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (7,7) := by decide
  have part_86_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140877076930576,285628476358752,false⟩)
    (v0 := (37,37)) (v1 := (29,29)) (v2 := (25,25)) (v3 := (29,45)) (v4 := (13,21)) (v5 := (7,7)) (v6 := (23,23)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (17,25)) (v10 := (0,0)) (v11 := (14,14)) (v12 := (11,11)) (v13 := (7,7)) (v14 := (0,0))
    part_86_0 part_86_1 part_86_2 part_86_3 part_86_4 part_86_5 part_86_6 part_86_7 part_86_8 part_86_9 part_86_10 part_86_11 part_86_12 part_86_13 part_86_14

theorem row_87 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (252,220) := by
  have part_87_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (0,0) := by decide
  have part_87_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (11,11) := by decide
  have part_87_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (17,25) := by decide
  have part_87_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (27,19) := by decide
  have part_87_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (35,19) := by decide
  have part_87_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (38,38) := by decide
  have part_87_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (4,12) := by decide
  have part_87_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (23,31) := by decide
  have part_87_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (70,38) := by decide
  have part_87_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (14,14) := by decide
  have part_87_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (13,13) := by decide
  have part_87_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (0,0) := by decide
  have part_87_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (0,0) := by decide
  have part_87_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (0,0) := by decide
  have part_87_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322146627600,496738336964704,false⟩)
    (v0 := (0,0)) (v1 := (11,11)) (v2 := (17,25)) (v3 := (27,19)) (v4 := (35,19)) (v5 := (38,38)) (v6 := (4,12)) (v7 := (23,31)) (v8 := (70,38)) (v9 := (14,14)) (v10 := (13,13)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_87_0 part_87_1 part_87_2 part_87_3 part_87_4 part_87_5 part_87_6 part_87_7 part_87_8 part_87_9 part_87_10 part_87_11 part_87_12 part_87_13 part_87_14

theorem group_10 : total BKWLatinSevenData2.terms10 chunk = (1928,1800) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_80) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_81) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_82) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_83) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_84) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_85) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_86) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_87) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount10
