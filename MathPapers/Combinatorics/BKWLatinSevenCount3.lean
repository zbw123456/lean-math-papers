import MathPapers.Combinatorics.BKWLatinSevenCount2

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount3

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_24 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (244,212) := by
  have part_24_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (4,4) := by decide
  have part_24_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (23,23) := by decide
  have part_24_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (16,24) := by decide
  have part_24_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (31,23) := by decide
  have part_24_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (0,0) := by decide
  have part_24_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (11,11) := by decide
  have part_24_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (6,6) := by decide
  have part_24_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (36,28) := by decide
  have part_24_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (19,11) := by decide
  have part_24_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (10,10) := by decide
  have part_24_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (20,20) := by decide
  have part_24_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (20,20) := by decide
  have part_24_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (41,17) := by decide
  have part_24_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (7,15) := by decide
  have part_24_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322351063056,496737928093792,true⟩)
    (v0 := (4,4)) (v1 := (23,23)) (v2 := (16,24)) (v3 := (31,23)) (v4 := (0,0)) (v5 := (11,11)) (v6 := (6,6)) (v7 := (36,28)) (v8 := (19,11)) (v9 := (10,10)) (v10 := (20,20)) (v11 := (20,20)) (v12 := (41,17)) (v13 := (7,15)) (v14 := (0,0))
    part_24_0 part_24_1 part_24_2 part_24_3 part_24_4 part_24_5 part_24_6 part_24_7 part_24_8 part_24_9 part_24_10 part_24_11 part_24_12 part_24_13 part_24_14

theorem row_25 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (212,244) := by
  have part_25_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (6,6) := by decide
  have part_25_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (24,24) := by decide
  have part_25_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (8,32) := by decide
  have part_25_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (11,35) := by decide
  have part_25_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (4,4) := by decide
  have part_25_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (12,12) := by decide
  have part_25_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (0,0) := by decide
  have part_25_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (31,15) := by decide
  have part_25_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (23,23) := by decide
  have part_25_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (12,12) := by decide
  have part_25_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (20,20) := by decide
  have part_25_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (12,12) := by decide
  have part_25_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (30,14) := by decide
  have part_25_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (19,35) := by decide
  have part_25_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35322084724752,496738460770400,false⟩)
    (v0 := (6,6)) (v1 := (24,24)) (v2 := (8,32)) (v3 := (11,35)) (v4 := (4,4)) (v5 := (12,12)) (v6 := (0,0)) (v7 := (31,15)) (v8 := (23,23)) (v9 := (12,12)) (v10 := (20,20)) (v11 := (12,12)) (v12 := (30,14)) (v13 := (19,35)) (v14 := (0,0))
    part_25_0 part_25_1 part_25_2 part_25_3 part_25_4 part_25_5 part_25_6 part_25_7 part_25_8 part_25_9 part_25_10 part_25_11 part_25_12 part_25_13 part_25_14

theorem row_26 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (232,232) := by
  have part_26_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (0,0) := by decide
  have part_26_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (22,38) := by decide
  have part_26_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (13,13) := by decide
  have part_26_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (21,37) := by decide
  have part_26_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (6,6) := by decide
  have part_26_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (11,11) := by decide
  have part_26_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (0,0) := by decide
  have part_26_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (20,20) := by decide
  have part_26_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (26,26) := by decide
  have part_26_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (20,20) := by decide
  have part_26_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (16,16) := by decide
  have part_26_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (12,12) := by decide
  have part_26_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (32,16) := by decide
  have part_26_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (33,17) := by decide
  have part_26_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219810816016,496943008587872,true⟩)
    (v0 := (0,0)) (v1 := (22,38)) (v2 := (13,13)) (v3 := (21,37)) (v4 := (6,6)) (v5 := (11,11)) (v6 := (0,0)) (v7 := (20,20)) (v8 := (26,26)) (v9 := (20,20)) (v10 := (16,16)) (v11 := (12,12)) (v12 := (32,16)) (v13 := (33,17)) (v14 := (0,0))
    part_26_0 part_26_1 part_26_2 part_26_3 part_26_4 part_26_5 part_26_6 part_26_7 part_26_8 part_26_9 part_26_10 part_26_11 part_26_12 part_26_13 part_26_14

theorem row_27 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (252,220) := by
  have part_27_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (10,2) := by decide
  have part_27_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (6,6) := by decide
  have part_27_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (13,13) := by decide
  have part_27_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (19,11) := by decide
  have part_27_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (22,22) := by decide
  have part_27_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (5,5) := by decide
  have part_27_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (5,5) := by decide
  have part_27_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (12,12) := by decide
  have part_27_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (22,22) := by decide
  have part_27_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (25,25) := by decide
  have part_27_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (38,38) := by decide
  have part_27_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (36,28) := by decide
  have part_27_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (36,20) := by decide
  have part_27_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (3,11) := by decide
  have part_27_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254300049552,496874030120800,false⟩)
    (v0 := (10,2)) (v1 := (6,6)) (v2 := (13,13)) (v3 := (19,11)) (v4 := (22,22)) (v5 := (5,5)) (v6 := (5,5)) (v7 := (12,12)) (v8 := (22,22)) (v9 := (25,25)) (v10 := (38,38)) (v11 := (36,28)) (v12 := (36,20)) (v13 := (3,11)) (v14 := (0,0))
    part_27_0 part_27_1 part_27_2 part_27_3 part_27_4 part_27_5 part_27_6 part_27_7 part_27_8 part_27_9 part_27_10 part_27_11 part_27_12 part_27_13 part_27_14

theorem row_28 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (252,220) := by
  have part_28_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (5,5) := by decide
  have part_28_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (10,18) := by decide
  have part_28_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (13,13) := by decide
  have part_28_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (24,16) := by decide
  have part_28_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (0,0) := by decide
  have part_28_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (0,0) := by decide
  have part_28_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (6,6) := by decide
  have part_28_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (14,14) := by decide
  have part_28_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (21,21) := by decide
  have part_28_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (19,19) := by decide
  have part_28_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (50,34) := by decide
  have part_28_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (29,29) := by decide
  have part_28_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (58,26) := by decide
  have part_28_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (3,19) := by decide
  have part_28_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254299545616,496874031128672,true⟩)
    (v0 := (5,5)) (v1 := (10,18)) (v2 := (13,13)) (v3 := (24,16)) (v4 := (0,0)) (v5 := (0,0)) (v6 := (6,6)) (v7 := (14,14)) (v8 := (21,21)) (v9 := (19,19)) (v10 := (50,34)) (v11 := (29,29)) (v12 := (58,26)) (v13 := (3,19)) (v14 := (0,0))
    part_28_0 part_28_1 part_28_2 part_28_3 part_28_4 part_28_5 part_28_6 part_28_7 part_28_8 part_28_9 part_28_10 part_28_11 part_28_12 part_28_13 part_28_14

theorem row_29 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (244,212) := by
  have part_29_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (6,6) := by decide
  have part_29_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (25,25) := by decide
  have part_29_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (13,13) := by decide
  have part_29_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (29,29) := by decide
  have part_29_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (4,4) := by decide
  have part_29_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (5,5) := by decide
  have part_29_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (5,5) := by decide
  have part_29_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (37,29) := by decide
  have part_29_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (14,14) := by decide
  have part_29_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (22,14) := by decide
  have part_29_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (18,18) := by decide
  have part_29_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (16,24) := by decide
  have part_29_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (49,17) := by decide
  have part_29_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (1,9) := by decide
  have part_29_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35254168457232,496874293305440,false⟩)
    (v0 := (6,6)) (v1 := (25,25)) (v2 := (13,13)) (v3 := (29,29)) (v4 := (4,4)) (v5 := (5,5)) (v6 := (5,5)) (v7 := (37,29)) (v8 := (14,14)) (v9 := (22,14)) (v10 := (18,18)) (v11 := (16,24)) (v12 := (49,17)) (v13 := (1,9)) (v14 := (0,0))
    part_29_0 part_29_1 part_29_2 part_29_3 part_29_4 part_29_5 part_29_6 part_29_7 part_29_8 part_29_9 part_29_10 part_29_11 part_29_12 part_29_13 part_29_14

theorem row_30 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (200,264) := by
  have part_30_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (3,11) := by decide
  have part_30_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (24,24) := by decide
  have part_30_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (10,18) := by decide
  have part_30_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (20,36) := by decide
  have part_30_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (6,6) := by decide
  have part_30_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (6,6) := by decide
  have part_30_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (4,12) := by decide
  have part_30_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (42,26) := by decide
  have part_30_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (10,10) := by decide
  have part_30_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (16,24) := by decide
  have part_30_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (21,29) := by decide
  have part_30_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (6,22) := by decide
  have part_30_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (24,24) := by decide
  have part_30_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (8,16) := by decide
  have part_30_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35253369442320,496875891335264,true⟩)
    (v0 := (3,11)) (v1 := (24,24)) (v2 := (10,18)) (v3 := (20,36)) (v4 := (6,6)) (v5 := (6,6)) (v6 := (4,12)) (v7 := (42,26)) (v8 := (10,10)) (v9 := (16,24)) (v10 := (21,29)) (v11 := (6,22)) (v12 := (24,24)) (v13 := (8,16)) (v14 := (0,0))
    part_30_0 part_30_1 part_30_2 part_30_3 part_30_4 part_30_5 part_30_6 part_30_7 part_30_8 part_30_9 part_30_10 part_30_11 part_30_12 part_30_13 part_30_14

theorem row_31 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (212,244) := by
  have part_31_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (0,0) := by decide
  have part_31_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (22,30) := by decide
  have part_31_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (7,15) := by decide
  have part_31_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (29,45) := by decide
  have part_31_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (0,0) := by decide
  have part_31_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (13,13) := by decide
  have part_31_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (0,0) := by decide
  have part_31_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (37,37) := by decide
  have part_31_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (17,9) := by decide
  have part_31_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (16,24) := by decide
  have part_31_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (23,23) := by decide
  have part_31_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (12,12) := by decide
  have part_31_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (8,16) := by decide
  have part_31_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (28,20) := by decide
  have part_31_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35219278139408,496944073941088,false⟩)
    (v0 := (0,0)) (v1 := (22,30)) (v2 := (7,15)) (v3 := (29,45)) (v4 := (0,0)) (v5 := (13,13)) (v6 := (0,0)) (v7 := (37,37)) (v8 := (17,9)) (v9 := (16,24)) (v10 := (23,23)) (v11 := (12,12)) (v12 := (8,16)) (v13 := (28,20)) (v14 := (0,0))
    part_31_0 part_31_1 part_31_2 part_31_3 part_31_4 part_31_5 part_31_6 part_31_7 part_31_8 part_31_9 part_31_10 part_31_11 part_31_12 part_31_13 part_31_14

theorem group_3 : total BKWLatinSevenData2.terms3 chunk = (1848,1848) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_24) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_25) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_26) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_27) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_28) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_29) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_30) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_31) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount3
