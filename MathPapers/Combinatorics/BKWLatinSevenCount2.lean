import MathPapers.Combinatorics.BKWLatinSevenCount1

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount2

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_16 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (252,220) := by
  have part_16_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (0,0) := by decide
  have part_16_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (10,10) := by decide
  have part_16_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (13,13) := by decide
  have part_16_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (29,13) := by decide
  have part_16_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (25,25) := by decide
  have part_16_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (20,36) := by decide
  have part_16_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (0,0) := by decide
  have part_16_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (10,10) := by decide
  have part_16_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (38,38) := by decide
  have part_16_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (8,8) := by decide
  have part_16_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (35,35) := by decide
  have part_16_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (25,9) := by decide
  have part_16_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (22,14) := by decide
  have part_16_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (17,9) := by decide
  have part_16_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35339058053264,496704514113376,true⟩)
    (v0 := (0,0)) (v1 := (10,10)) (v2 := (13,13)) (v3 := (29,13)) (v4 := (25,25)) (v5 := (20,36)) (v6 := (0,0)) (v7 := (10,10)) (v8 := (38,38)) (v9 := (8,8)) (v10 := (35,35)) (v11 := (25,9)) (v12 := (22,14)) (v13 := (17,9)) (v14 := (0,0))
    part_16_0 part_16_1 part_16_2 part_16_3 part_16_4 part_16_5 part_16_6 part_16_7 part_16_8 part_16_9 part_16_10 part_16_11 part_16_12 part_16_13 part_16_14

theorem row_17 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (220,252) := by
  have part_17_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (0,0) := by decide
  have part_17_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (0,0) := by decide
  have part_17_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (8,16) := by decide
  have part_17_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (0,0) := by decide
  have part_17_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (24,32) := by decide
  have part_17_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (16,48) := by decide
  have part_17_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (0,0) := by decide
  have part_17_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (23,23) := by decide
  have part_17_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (26,26) := by decide
  have part_17_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (24,24) := by decide
  have part_17_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (20,20) := by decide
  have part_17_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (36,28) := by decide
  have part_17_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (29,21) := by decide
  have part_17_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (14,14) := by decide
  have part_17_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35338995630224,496704638959456,false⟩)
    (v0 := (0,0)) (v1 := (0,0)) (v2 := (8,16)) (v3 := (0,0)) (v4 := (24,32)) (v5 := (16,48)) (v6 := (0,0)) (v7 := (23,23)) (v8 := (26,26)) (v9 := (24,24)) (v10 := (20,20)) (v11 := (36,28)) (v12 := (29,21)) (v13 := (14,14)) (v14 := (0,0))
    part_17_0 part_17_1 part_17_2 part_17_3 part_17_4 part_17_5 part_17_6 part_17_7 part_17_8 part_17_9 part_17_10 part_17_11 part_17_12 part_17_13 part_17_14

theorem row_18 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (200,264) := by
  have part_18_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (0,0) := by decide
  have part_18_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (11,11) := by decide
  have part_18_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (0,0) := by decide
  have part_18_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (7,31) := by decide
  have part_18_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (7,7) := by decide
  have part_18_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (7,23) := by decide
  have part_18_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (0,0) := by decide
  have part_18_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (28,20) := by decide
  have part_18_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (22,30) := by decide
  have part_18_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (21,21) := by decide
  have part_18_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (25,25) := by decide
  have part_18_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (29,29) := by decide
  have part_18_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (25,33) := by decide
  have part_18_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (18,34) := by decide
  have part_18_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35338995126288,496704639967328,true⟩)
    (v0 := (0,0)) (v1 := (11,11)) (v2 := (0,0)) (v3 := (7,31)) (v4 := (7,7)) (v5 := (7,23)) (v6 := (0,0)) (v7 := (28,20)) (v8 := (22,30)) (v9 := (21,21)) (v10 := (25,25)) (v11 := (29,29)) (v12 := (25,33)) (v13 := (18,34)) (v14 := (0,0))
    part_18_0 part_18_1 part_18_2 part_18_3 part_18_4 part_18_5 part_18_6 part_18_7 part_18_8 part_18_9 part_18_10 part_18_11 part_18_12 part_18_13 part_18_14

theorem row_19 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (212,244) := by
  have part_19_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (0,0) := by decide
  have part_19_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (14,14) := by decide
  have part_19_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (0,0) := by decide
  have part_19_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (18,18) := by decide
  have part_19_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (6,6) := by decide
  have part_19_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (11,19) := by decide
  have part_19_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (0,0) := by decide
  have part_19_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (17,9) := by decide
  have part_19_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (44,36) := by decide
  have part_19_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (17,17) := by decide
  have part_19_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (25,25) := by decide
  have part_19_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (26,26) := by decide
  have part_19_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (23,39) := by decide
  have part_19_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (11,35) := by decide
  have part_19_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35338993045520,496704644128864,false⟩)
    (v0 := (0,0)) (v1 := (14,14)) (v2 := (0,0)) (v3 := (18,18)) (v4 := (6,6)) (v5 := (11,19)) (v6 := (0,0)) (v7 := (17,9)) (v8 := (44,36)) (v9 := (17,17)) (v10 := (25,25)) (v11 := (26,26)) (v12 := (23,39)) (v13 := (11,35)) (v14 := (0,0))
    part_19_0 part_19_1 part_19_2 part_19_3 part_19_4 part_19_5 part_19_6 part_19_7 part_19_8 part_19_9 part_19_10 part_19_11 part_19_12 part_19_13 part_19_14

theorem row_20 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (232,232) := by
  have part_20_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (7,7) := by decide
  have part_20_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (21,21) := by decide
  have part_20_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (16,24) := by decide
  have part_20_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (17,25) := by decide
  have part_20_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (0,0) := by decide
  have part_20_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (0,0) := by decide
  have part_20_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (12,4) := by decide
  have part_20_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (24,16) := by decide
  have part_20_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (26,10) := by decide
  have part_20_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (12,12) := by decide
  have part_20_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (18,26) := by decide
  have part_20_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (25,17) := by decide
  have part_20_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (32,16) := by decide
  have part_20_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (22,54) := by decide
  have part_20_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322213732368,496738202755168,true⟩)
    (v0 := (7,7)) (v1 := (21,21)) (v2 := (16,24)) (v3 := (17,25)) (v4 := (0,0)) (v5 := (0,0)) (v6 := (12,4)) (v7 := (24,16)) (v8 := (26,10)) (v9 := (12,12)) (v10 := (18,26)) (v11 := (25,17)) (v12 := (32,16)) (v13 := (22,54)) (v14 := (0,0))
    part_20_0 part_20_1 part_20_2 part_20_3 part_20_4 part_20_5 part_20_6 part_20_7 part_20_8 part_20_9 part_20_10 part_20_11 part_20_12 part_20_13 part_20_14

theorem row_21 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (220,252) := by
  have part_21_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (0,0) := by decide
  have part_21_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (14,38) := by decide
  have part_21_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (11,11) := by decide
  have part_21_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (17,25) := by decide
  have part_21_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (0,0) := by decide
  have part_21_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (0,0) := by decide
  have part_21_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (0,0) := by decide
  have part_21_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (19,19) := by decide
  have part_21_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (19,19) := by decide
  have part_21_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (13,13) := by decide
  have part_21_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (42,34) := by decide
  have part_21_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (15,23) := by decide
  have part_21_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (35,27) := by decide
  have part_21_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (35,43) := by decide
  have part_21_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219939823632,496942750572640,false⟩)
    (v0 := (0,0)) (v1 := (14,38)) (v2 := (11,11)) (v3 := (17,25)) (v4 := (0,0)) (v5 := (0,0)) (v6 := (0,0)) (v7 := (19,19)) (v8 := (19,19)) (v9 := (13,13)) (v10 := (42,34)) (v11 := (15,23)) (v12 := (35,27)) (v13 := (35,43)) (v14 := (0,0))
    part_21_0 part_21_1 part_21_2 part_21_3 part_21_4 part_21_5 part_21_6 part_21_7 part_21_8 part_21_9 part_21_10 part_21_11 part_21_12 part_21_13 part_21_14

theorem row_22 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (264,200) := by
  have part_22_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (7,7) := by decide
  have part_22_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (6,6) := by decide
  have part_22_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (23,15) := by decide
  have part_22_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (19,11) := by decide
  have part_22_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (17,17) := by decide
  have part_22_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (11,11) := by decide
  have part_22_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (5,5) := by decide
  have part_22_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (15,15) := by decide
  have part_22_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (18,18) := by decide
  have part_22_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (27,27) := by decide
  have part_22_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (24,24) := by decide
  have part_22_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (46,22) := by decide
  have part_22_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (32,8) := by decide
  have part_22_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (14,14) := by decide
  have part_22_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322482655376,496737664909152,true⟩)
    (v0 := (7,7)) (v1 := (6,6)) (v2 := (23,15)) (v3 := (19,11)) (v4 := (17,17)) (v5 := (11,11)) (v6 := (5,5)) (v7 := (15,15)) (v8 := (18,18)) (v9 := (27,27)) (v10 := (24,24)) (v11 := (46,22)) (v12 := (32,8)) (v13 := (14,14)) (v14 := (0,0))
    part_22_0 part_22_1 part_22_2 part_22_3 part_22_4 part_22_5 part_22_6 part_22_7 part_22_8 part_22_9 part_22_10 part_22_11 part_22_12 part_22_13 part_22_14

theorem row_23 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (244,212) := by
  have part_23_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (6,6) := by decide
  have part_23_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (13,13) := by decide
  have part_23_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (16,24) := by decide
  have part_23_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (24,16) := by decide
  have part_23_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (0,0) := by decide
  have part_23_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (0,0) := by decide
  have part_23_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (5,5) := by decide
  have part_23_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (20,20) := by decide
  have part_23_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (26,10) := by decide
  have part_23_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (19,19) := by decide
  have part_23_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (23,23) := by decide
  have part_23_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (30,30) := by decide
  have part_23_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (47,15) := by decide
  have part_23_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (15,31) := by decide
  have part_23_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322482151440,496737665917024,false⟩)
    (v0 := (6,6)) (v1 := (13,13)) (v2 := (16,24)) (v3 := (24,16)) (v4 := (0,0)) (v5 := (0,0)) (v6 := (5,5)) (v7 := (20,20)) (v8 := (26,10)) (v9 := (19,19)) (v10 := (23,23)) (v11 := (30,30)) (v12 := (47,15)) (v13 := (15,31)) (v14 := (0,0))
    part_23_0 part_23_1 part_23_2 part_23_3 part_23_4 part_23_5 part_23_6 part_23_7 part_23_8 part_23_9 part_23_10 part_23_11 part_23_12 part_23_13 part_23_14

theorem group_2 : total BKWLatinSevenData2.terms2 chunk = (1844,1876) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_16) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_17) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_18) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_19) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_20) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_21) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_22) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_23) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount2
