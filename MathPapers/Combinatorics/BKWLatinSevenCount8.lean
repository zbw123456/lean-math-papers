import MathPapers.Combinatorics.BKWLatinSevenCount7

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount8

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_64 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (280,216) := by
  have part_64_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (13,13) := by decide
  have part_64_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (18,18) := by decide
  have part_64_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (7,7) := by decide
  have part_64_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (14,14) := by decide
  have part_64_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (27,27) := by decide
  have part_64_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (24,16) := by decide
  have part_64_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (23,15) := by decide
  have part_64_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (0,0) := by decide
  have part_64_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (0,0) := by decide
  have part_64_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (21,21) := by decide
  have part_64_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (0,0) := by decide
  have part_64_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (21,21) := by decide
  have part_64_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (59,27) := by decide
  have part_64_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (39,23) := by decide
  have part_64_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140807415809040,285767798601824,false⟩)
    (v0 := (13,13)) (v1 := (18,18)) (v2 := (7,7)) (v3 := (14,14)) (v4 := (27,27)) (v5 := (24,16)) (v6 := (23,15)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (21,21)) (v10 := (0,0)) (v11 := (21,21)) (v12 := (59,27)) (v13 := (39,23)) (v14 := (14,14))
    part_64_0 part_64_1 part_64_2 part_64_3 part_64_4 part_64_5 part_64_6 part_64_7 part_64_8 part_64_9 part_64_10 part_64_11 part_64_12 part_64_13 part_64_14

theorem row_65 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (252,220) := by
  have part_65_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (21,21) := by decide
  have part_65_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (29,29) := by decide
  have part_65_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (19,19) := by decide
  have part_65_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (18,18) := by decide
  have part_65_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (18,34) := by decide
  have part_65_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (26,18) := by decide
  have part_65_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (29,21) := by decide
  have part_65_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (0,0) := by decide
  have part_65_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (0,0) := by decide
  have part_65_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (0,0) := by decide
  have part_65_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (0,0) := by decide
  have part_65_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (19,19) := by decide
  have part_65_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (40,24) := by decide
  have part_65_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (15,7) := by decide
  have part_65_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩) = (18,10) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140807284720656,285768060778592,true⟩)
    (v0 := (21,21)) (v1 := (29,29)) (v2 := (19,19)) (v3 := (18,18)) (v4 := (18,34)) (v5 := (26,18)) (v6 := (29,21)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (19,19)) (v12 := (40,24)) (v13 := (15,7)) (v14 := (18,10))
    part_65_0 part_65_1 part_65_2 part_65_3 part_65_4 part_65_5 part_65_6 part_65_7 part_65_8 part_65_9 part_65_10 part_65_11 part_65_12 part_65_13 part_65_14

theorem row_66 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (232,232) := by
  have part_66_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (35,19) := by decide
  have part_66_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (29,37) := by decide
  have part_66_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (21,13) := by decide
  have part_66_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (16,16) := by decide
  have part_66_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (20,28) := by decide
  have part_66_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (24,24) := by decide
  have part_66_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (23,31) := by decide
  have part_66_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (0,0) := by decide
  have part_66_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (0,0) := by decide
  have part_66_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (0,0) := by decide
  have part_66_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (0,0) := by decide
  have part_66_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (13,13) := by decide
  have part_66_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (22,30) := by decide
  have part_66_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (15,7) := by decide
  have part_66_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140806485705744,285769658808416,false⟩)
    (v0 := (35,19)) (v1 := (29,37)) (v2 := (21,13)) (v3 := (16,16)) (v4 := (20,28)) (v5 := (24,24)) (v6 := (23,31)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (13,13)) (v12 := (22,30)) (v13 := (15,7)) (v14 := (14,14))
    part_66_0 part_66_1 part_66_2 part_66_3 part_66_4 part_66_5 part_66_6 part_66_7 part_66_8 part_66_9 part_66_10 part_66_11 part_66_12 part_66_13 part_66_14

theorem row_67 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (240,240) := by
  have part_67_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (38,22) := by decide
  have part_67_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (51,35) := by decide
  have part_67_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (13,13) := by decide
  have part_67_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (16,24) := by decide
  have part_67_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (13,13) := by decide
  have part_67_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (25,41) := by decide
  have part_67_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (16,24) := by decide
  have part_67_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (0,0) := by decide
  have part_67_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (0,0) := by decide
  have part_67_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (0,0) := by decide
  have part_67_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (0,0) := by decide
  have part_67_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (14,14) := by decide
  have part_67_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (13,21) := by decide
  have part_67_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (34,18) := by decide
  have part_67_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩) = (7,15) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140772394402832,285837841414240,true⟩)
    (v0 := (38,22)) (v1 := (51,35)) (v2 := (13,13)) (v3 := (16,24)) (v4 := (13,13)) (v5 := (25,41)) (v6 := (16,24)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (14,14)) (v12 := (13,21)) (v13 := (34,18)) (v14 := (7,15))
    part_67_0 part_67_1 part_67_2 part_67_3 part_67_4 part_67_5 part_67_6 part_67_7 part_67_8 part_67_9 part_67_10 part_67_11 part_67_12 part_67_13 part_67_14

theorem row_68 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (220,252) := by
  have part_68_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (13,13) := by decide
  have part_68_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (14,22) := by decide
  have part_68_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (19,19) := by decide
  have part_68_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (19,11) := by decide
  have part_68_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (26,26) := by decide
  have part_68_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (22,22) := by decide
  have part_68_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (30,30) := by decide
  have part_68_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (25,25) := by decide
  have part_68_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (13,13) := by decide
  have part_68_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (0,0) := by decide
  have part_68_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (21,29) := by decide
  have part_68_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (1,9) := by decide
  have part_68_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (7,15) := by decide
  have part_68_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (6,6) := by decide
  have part_68_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩) = (4,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17661242115088,532060145989728,true⟩)
    (v0 := (13,13)) (v1 := (14,22)) (v2 := (19,19)) (v3 := (19,11)) (v4 := (26,26)) (v5 := (22,22)) (v6 := (30,30)) (v7 := (25,25)) (v8 := (13,13)) (v9 := (0,0)) (v10 := (21,29)) (v11 := (1,9)) (v12 := (7,15)) (v13 := (6,6)) (v14 := (4,12))
    part_68_0 part_68_1 part_68_2 part_68_3 part_68_4 part_68_5 part_68_6 part_68_7 part_68_8 part_68_9 part_68_10 part_68_11 part_68_12 part_68_13 part_68_14

theorem row_69 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (212,244) := by
  have part_69_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (12,12) := by decide
  have part_69_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (32,24) := by decide
  have part_69_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (13,13) := by decide
  have part_69_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (13,13) := by decide
  have part_69_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (11,11) := by decide
  have part_69_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (32,40) := by decide
  have part_69_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (24,16) := by decide
  have part_69_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (21,29) := by decide
  have part_69_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (9,17) := by decide
  have part_69_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (0,0) := by decide
  have part_69_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (21,29) := by decide
  have part_69_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (1,9) := by decide
  have part_69_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (7,7) := by decide
  have part_69_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (12,12) := by decide
  have part_69_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩) = (4,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17627150812176,532128328595552,false⟩)
    (v0 := (12,12)) (v1 := (32,24)) (v2 := (13,13)) (v3 := (13,13)) (v4 := (11,11)) (v5 := (32,40)) (v6 := (24,16)) (v7 := (21,29)) (v8 := (9,17)) (v9 := (0,0)) (v10 := (21,29)) (v11 := (1,9)) (v12 := (7,7)) (v13 := (12,12)) (v14 := (4,12))
    part_69_0 part_69_1 part_69_2 part_69_3 part_69_4 part_69_5 part_69_6 part_69_7 part_69_8 part_69_9 part_69_10 part_69_11 part_69_12 part_69_13 part_69_14

theorem row_70 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (244,212) := by
  have part_70_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (19,19) := by decide
  have part_70_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (12,12) := by decide
  have part_70_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (6,6) := by decide
  have part_70_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (17,9) := by decide
  have part_70_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (31,23) := by decide
  have part_70_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (23,15) := by decide
  have part_70_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (27,19) := by decide
  have part_70_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (24,24) := by decide
  have part_70_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (32,16) := by decide
  have part_70_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (0,0) := by decide
  have part_70_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (29,21) := by decide
  have part_70_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (7,15) := by decide
  have part_70_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (10,18) := by decide
  have part_70_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (4,4) := by decide
  have part_70_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩) = (3,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8933868569616,549514893080672,false⟩)
    (v0 := (19,19)) (v1 := (12,12)) (v2 := (6,6)) (v3 := (17,9)) (v4 := (31,23)) (v5 := (23,15)) (v6 := (27,19)) (v7 := (24,24)) (v8 := (32,16)) (v9 := (0,0)) (v10 := (29,21)) (v11 := (7,15)) (v12 := (10,18)) (v13 := (4,4)) (v14 := (3,11))
    part_70_0 part_70_1 part_70_2 part_70_3 part_70_4 part_70_5 part_70_6 part_70_7 part_70_8 part_70_9 part_70_10 part_70_11 part_70_12 part_70_13 part_70_14

theorem row_71 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (264,200) := by
  have part_71_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (11,11) := by decide
  have part_71_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (11,11) := by decide
  have part_71_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (0,0) := by decide
  have part_71_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (12,12) := by decide
  have part_71_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (30,22) := by decide
  have part_71_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (24,16) := by decide
  have part_71_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (40,24) := by decide
  have part_71_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (26,26) := by decide
  have part_71_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (29,21) := by decide
  have part_71_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (0,0) := by decide
  have part_71_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (33,25) := by decide
  have part_71_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (6,6) := by decide
  have part_71_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (18,10) := by decide
  have part_71_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (11,3) := by decide
  have part_71_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩) = (13,13) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8831594660880,549719440898144,true⟩)
    (v0 := (11,11)) (v1 := (11,11)) (v2 := (0,0)) (v3 := (12,12)) (v4 := (30,22)) (v5 := (24,16)) (v6 := (40,24)) (v7 := (26,26)) (v8 := (29,21)) (v9 := (0,0)) (v10 := (33,25)) (v11 := (6,6)) (v12 := (18,10)) (v13 := (11,3)) (v14 := (13,13))
    part_71_0 part_71_1 part_71_2 part_71_3 part_71_4 part_71_5 part_71_6 part_71_7 part_71_8 part_71_9 part_71_10 part_71_11 part_71_12 part_71_13 part_71_14

theorem group_8 : total BKWLatinSevenData2.terms8 chunk = (1944,1816) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_64) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_65) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_66) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_67) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_68) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_69) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_70) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_71) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount8
