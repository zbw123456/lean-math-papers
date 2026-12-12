import MathPapers.Combinatorics.BKWLatinSevenCount6

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount7

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_56 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (232,232) := by
  have part_56_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (17,9) := by decide
  have part_56_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (18,18) := by decide
  have part_56_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (15,15) := by decide
  have part_56_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (0,0) := by decide
  have part_56_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (26,26) := by decide
  have part_56_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (25,25) := by decide
  have part_56_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (19,19) := by decide
  have part_56_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (0,0) := by decide
  have part_56_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (0,0) := by decide
  have part_56_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (22,30) := by decide
  have part_56_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (0,0) := by decide
  have part_56_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (20,20) := by decide
  have part_56_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (26,26) := by decide
  have part_56_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (39,39) := by decide
  have part_56_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩) = (5,5) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140892111389712,285598407440480,false⟩)
    (v0 := (17,9)) (v1 := (18,18)) (v2 := (15,15)) (v3 := (0,0)) (v4 := (26,26)) (v5 := (25,25)) (v6 := (19,19)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (22,30)) (v10 := (0,0)) (v11 := (20,20)) (v12 := (26,26)) (v13 := (39,39)) (v14 := (5,5))
    part_56_0 part_56_1 part_56_2 part_56_3 part_56_4 part_56_5 part_56_6 part_56_7 part_56_8 part_56_9 part_56_10 part_56_11 part_56_12 part_56_13 part_56_14

theorem row_57 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (240,240) := by
  have part_57_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (17,9) := by decide
  have part_57_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (23,15) := by decide
  have part_57_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (20,20) := by decide
  have part_57_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (0,0) := by decide
  have part_57_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (24,24) := by decide
  have part_57_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (18,34) := by decide
  have part_57_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (18,18) := by decide
  have part_57_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (0,0) := by decide
  have part_57_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (0,0) := by decide
  have part_57_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (22,30) := by decide
  have part_57_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (0,0) := by decide
  have part_57_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (22,30) := by decide
  have part_57_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (24,24) := by decide
  have part_57_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (40,24) := by decide
  have part_57_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩) = (12,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140892109308944,285598411602016,true⟩)
    (v0 := (17,9)) (v1 := (23,15)) (v2 := (20,20)) (v3 := (0,0)) (v4 := (24,24)) (v5 := (18,34)) (v6 := (18,18)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (22,30)) (v10 := (0,0)) (v11 := (22,30)) (v12 := (24,24)) (v13 := (40,24)) (v14 := (12,12))
    part_57_0 part_57_1 part_57_2 part_57_3 part_57_4 part_57_5 part_57_6 part_57_7 part_57_8 part_57_9 part_57_10 part_57_11 part_57_12 part_57_13 part_57_14

theorem row_58 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (264,200) := by
  have part_58_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (30,14) := by decide
  have part_58_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (41,25) := by decide
  have part_58_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (7,7) := by decide
  have part_58_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (12,12) := by decide
  have part_58_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (13,13) := by decide
  have part_58_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (17,17) := by decide
  have part_58_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (12,12) := by decide
  have part_58_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (0,0) := by decide
  have part_58_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (0,0) := by decide
  have part_58_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (13,13) := by decide
  have part_58_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (0,0) := by decide
  have part_58_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (13,13) := by decide
  have part_58_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (43,27) := by decide
  have part_58_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (51,35) := by decide
  have part_58_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩) = (12,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140875329995792,285631970228320,false⟩)
    (v0 := (30,14)) (v1 := (41,25)) (v2 := (7,7)) (v3 := (12,12)) (v4 := (13,13)) (v5 := (17,17)) (v6 := (12,12)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (13,13)) (v10 := (0,0)) (v11 := (13,13)) (v12 := (43,27)) (v13 := (51,35)) (v14 := (12,12))
    part_58_0 part_58_1 part_58_2 part_58_3 part_58_4 part_58_5 part_58_6 part_58_7 part_58_8 part_58_9 part_58_10 part_58_11 part_58_12 part_58_13 part_58_14

theorem row_59 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (304,176) := by
  have part_59_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (19,19) := by decide
  have part_59_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (26,26) := by decide
  have part_59_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (7,7) := by decide
  have part_59_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (14,14) := by decide
  have part_59_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (17,9) := by decide
  have part_59_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (29,13) := by decide
  have part_59_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (24,16) := by decide
  have part_59_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (0,0) := by decide
  have part_59_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (0,0) := by decide
  have part_59_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (14,14) := by decide
  have part_59_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (0,0) := by decide
  have part_59_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (14,14) := by decide
  have part_59_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (37,13) := by decide
  have part_59_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (76,20) := by decide
  have part_59_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩) = (27,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140773056087056,285836518045792,true⟩)
    (v0 := (19,19)) (v1 := (26,26)) (v2 := (7,7)) (v3 := (14,14)) (v4 := (17,9)) (v5 := (29,13)) (v6 := (24,16)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (14,14)) (v10 := (0,0)) (v11 := (14,14)) (v12 := (37,13)) (v13 := (76,20)) (v14 := (27,11))
    part_59_0 part_59_1 part_59_2 part_59_3 part_59_4 part_59_5 part_59_6 part_59_7 part_59_8 part_59_9 part_59_10 part_59_11 part_59_12 part_59_13 part_59_14

theorem row_60 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (252,220) := by
  have part_60_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (32,16) := by decide
  have part_60_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (23,23) := by decide
  have part_60_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (6,6) := by decide
  have part_60_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (15,15) := by decide
  have part_60_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (17,25) := by decide
  have part_60_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (24,32) := by decide
  have part_60_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (12,12) := by decide
  have part_60_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (0,0) := by decide
  have part_60_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (0,0) := by decide
  have part_60_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (21,21) := by decide
  have part_60_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (0,0) := by decide
  have part_60_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (18,18) := by decide
  have part_60_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (48,16) := by decide
  have part_60_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (31,31) := by decide
  have part_60_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩) = (5,5) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140875598414864,285631433390176,true⟩)
    (v0 := (32,16)) (v1 := (23,23)) (v2 := (6,6)) (v3 := (15,15)) (v4 := (17,25)) (v5 := (24,32)) (v6 := (12,12)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (21,21)) (v10 := (0,0)) (v11 := (18,18)) (v12 := (48,16)) (v13 := (31,31)) (v14 := (5,5))
    part_60_0 part_60_1 part_60_2 part_60_3 part_60_4 part_60_5 part_60_6 part_60_7 part_60_8 part_60_9 part_60_10 part_60_11 part_60_12 part_60_13 part_60_14

theorem row_61 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (212,244) := by
  have part_61_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (37,21) := by decide
  have part_61_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (35,35) := by decide
  have part_61_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (4,20) := by decide
  have part_61_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (13,21) := by decide
  have part_61_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (5,21) := by decide
  have part_61_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (32,40) := by decide
  have part_61_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (10,10) := by decide
  have part_61_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (0,0) := by decide
  have part_61_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (0,0) := by decide
  have part_61_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (0,0) := by decide
  have part_61_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (0,0) := by decide
  have part_61_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (12,28) := by decide
  have part_61_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (33,25) := by decide
  have part_61_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (23,15) := by decide
  have part_61_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩) = (8,8) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140875467326480,285631695566944,false⟩)
    (v0 := (37,21)) (v1 := (35,35)) (v2 := (4,20)) (v3 := (13,21)) (v4 := (5,21)) (v5 := (32,40)) (v6 := (10,10)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (12,28)) (v12 := (33,25)) (v13 := (23,15)) (v14 := (8,8))
    part_61_0 part_61_1 part_61_2 part_61_3 part_61_4 part_61_5 part_61_6 part_61_7 part_61_8 part_61_9 part_61_10 part_61_11 part_61_12 part_61_13 part_61_14

theorem row_62 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (244,212) := by
  have part_62_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (41,25) := by decide
  have part_62_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (27,27) := by decide
  have part_62_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (21,13) := by decide
  have part_62_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (6,6) := by decide
  have part_62_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (20,28) := by decide
  have part_62_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (28,28) := by decide
  have part_62_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (19,19) := by decide
  have part_62_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (0,0) := by decide
  have part_62_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (0,0) := by decide
  have part_62_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (0,0) := by decide
  have part_62_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (0,0) := by decide
  have part_62_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (7,15) := by decide
  have part_62_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (26,18) := by decide
  have part_62_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (34,18) := by decide
  have part_62_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩) = (15,15) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140875200988176,285632228243552,true⟩)
    (v0 := (41,25)) (v1 := (27,27)) (v2 := (21,13)) (v3 := (6,6)) (v4 := (20,28)) (v5 := (28,28)) (v6 := (19,19)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (7,15)) (v12 := (26,18)) (v13 := (34,18)) (v14 := (15,15))
    part_62_0 part_62_1 part_62_2 part_62_3 part_62_4 part_62_5 part_62_6 part_62_7 part_62_8 part_62_9 part_62_10 part_62_11 part_62_12 part_62_13 part_62_14

theorem row_63 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (264,200) := by
  have part_63_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (25,25) := by decide
  have part_63_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (35,35) := by decide
  have part_63_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (10,10) := by decide
  have part_63_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (7,7) := by decide
  have part_63_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (27,27) := by decide
  have part_63_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (29,29) := by decide
  have part_63_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (27,27) := by decide
  have part_63_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (0,0) := by decide
  have part_63_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (0,0) := by decide
  have part_63_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (0,0) := by decide
  have part_63_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (0,0) := by decide
  have part_63_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (10,10) := by decide
  have part_63_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (28,12) := by decide
  have part_63_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (44,12) := by decide
  have part_63_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩) = (22,6) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140772927079440,285836776061024,false⟩)
    (v0 := (25,25)) (v1 := (35,35)) (v2 := (10,10)) (v3 := (7,7)) (v4 := (27,27)) (v5 := (29,29)) (v6 := (27,27)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (10,10)) (v12 := (28,12)) (v13 := (44,12)) (v14 := (22,6))
    part_63_0 part_63_1 part_63_2 part_63_3 part_63_4 part_63_5 part_63_6 part_63_7 part_63_8 part_63_9 part_63_10 part_63_11 part_63_12 part_63_13 part_63_14

theorem group_7 : total BKWLatinSevenData2.terms7 chunk = (2012,1724) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_56) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_57) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_58) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_59) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_60) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_61) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_62) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_63) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount7
