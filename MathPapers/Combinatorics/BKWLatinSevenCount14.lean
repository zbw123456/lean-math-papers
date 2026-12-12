import MathPapers.Combinatorics.BKWLatinSevenCount13

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount14

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_112 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (264,200) := by
  have part_112_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (10,10) := by decide
  have part_112_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (18,18) := by decide
  have part_112_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (42,26) := by decide
  have part_112_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (32,16) := by decide
  have part_112_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (48,16) := by decide
  have part_112_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (2,10) := by decide
  have part_112_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (41,33) := by decide
  have part_112_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (21,29) := by decide
  have part_112_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (14,22) := by decide
  have part_112_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (14,14) := by decide
  have part_112_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (22,6) := by decide
  have part_112_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (0,0) := by decide
  have part_112_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (0,0) := by decide
  have part_112_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (0,0) := by decide
  have part_112_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663120138256,532056389943392,true⟩)
    (v0 := (10,10)) (v1 := (18,18)) (v2 := (42,26)) (v3 := (32,16)) (v4 := (48,16)) (v5 := (2,10)) (v6 := (41,33)) (v7 := (21,29)) (v8 := (14,22)) (v9 := (14,14)) (v10 := (22,6)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_112_0 part_112_1 part_112_2 part_112_3 part_112_4 part_112_5 part_112_6 part_112_7 part_112_8 part_112_9 part_112_10 part_112_11 part_112_12 part_112_13 part_112_14

theorem row_113 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (244,212) := by
  have part_113_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (18,10) := by decide
  have part_113_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (19,19) := by decide
  have part_113_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (13,21) := by decide
  have part_113_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (24,16) := by decide
  have part_113_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (27,11) := by decide
  have part_113_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (7,7) := by decide
  have part_113_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (36,28) := by decide
  have part_113_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (24,24) := by decide
  have part_113_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (19,19) := by decide
  have part_113_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (26,26) := by decide
  have part_113_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (7,7) := by decide
  have part_113_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (5,5) := by decide
  have part_113_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (12,12) := by decide
  have part_113_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (7,7) := by decide
  have part_113_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663055634448,532056518951008,false⟩)
    (v0 := (18,10)) (v1 := (19,19)) (v2 := (13,21)) (v3 := (24,16)) (v4 := (27,11)) (v5 := (7,7)) (v6 := (36,28)) (v7 := (24,24)) (v8 := (19,19)) (v9 := (26,26)) (v10 := (7,7)) (v11 := (5,5)) (v12 := (12,12)) (v13 := (7,7)) (v14 := (0,0))
    part_113_0 part_113_1 part_113_2 part_113_3 part_113_4 part_113_5 part_113_6 part_113_7 part_113_8 part_113_9 part_113_10 part_113_11 part_113_12 part_113_13 part_113_14

theorem row_114 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (304,176) := by
  have part_114_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (24,24) := by decide
  have part_114_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (21,21) := by decide
  have part_114_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (29,13) := by decide
  have part_114_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (33,9) := by decide
  have part_114_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (33,9) := by decide
  have part_114_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (0,0) := by decide
  have part_114_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (50,10) := by decide
  have part_114_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (48,24) := by decide
  have part_114_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (6,6) := by decide
  have part_114_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (28,28) := by decide
  have part_114_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (12,12) := by decide
  have part_114_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (0,0) := by decide
  have part_114_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (8,8) := by decide
  have part_114_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (0,0) := by decide
  have part_114_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩) = (12,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935747616912,549511134986080,true⟩)
    (v0 := (24,24)) (v1 := (21,21)) (v2 := (29,13)) (v3 := (33,9)) (v4 := (33,9)) (v5 := (0,0)) (v6 := (50,10)) (v7 := (48,24)) (v8 := (6,6)) (v9 := (28,28)) (v10 := (12,12)) (v11 := (0,0)) (v12 := (8,8)) (v13 := (0,0)) (v14 := (12,12))
    part_114_0 part_114_1 part_114_2 part_114_3 part_114_4 part_114_5 part_114_6 part_114_7 part_114_8 part_114_9 part_114_10 part_114_11 part_114_12 part_114_13 part_114_14

theorem row_115 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (264,200) := by
  have part_115_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (24,24) := by decide
  have part_115_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (17,17) := by decide
  have part_115_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (16,16) := by decide
  have part_115_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (17,17) := by decide
  have part_115_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (48,16) := by decide
  have part_115_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (7,7) := by decide
  have part_115_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (52,20) := by decide
  have part_115_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (40,40) := by decide
  have part_115_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (17,17) := by decide
  have part_115_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (14,14) := by decide
  have part_115_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (12,12) := by decide
  have part_115_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (0,0) := by decide
  have part_115_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (0,0) := by decide
  have part_115_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (0,0) := by decide
  have part_115_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935746592784,549511137034336,false⟩)
    (v0 := (24,24)) (v1 := (17,17)) (v2 := (16,16)) (v3 := (17,17)) (v4 := (48,16)) (v5 := (7,7)) (v6 := (52,20)) (v7 := (40,40)) (v8 := (17,17)) (v9 := (14,14)) (v10 := (12,12)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_115_0 part_115_1 part_115_2 part_115_3 part_115_4 part_115_5 part_115_6 part_115_7 part_115_8 part_115_9 part_115_10 part_115_11 part_115_12 part_115_13 part_115_14

theorem row_116 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (244,212) := by
  have part_116_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (25,17) := by decide
  have part_116_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (12,12) := by decide
  have part_116_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (12,20) := by decide
  have part_116_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (14,14) := by decide
  have part_116_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (25,17) := by decide
  have part_116_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (7,7) := by decide
  have part_116_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (41,25) := by decide
  have part_116_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (31,31) := by decide
  have part_116_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (19,19) := by decide
  have part_116_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (27,27) := by decide
  have part_116_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (7,7) := by decide
  have part_116_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (14,6) := by decide
  have part_116_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (4,4) := by decide
  have part_116_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (6,6) := by decide
  have part_116_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935682088976,549511266041952,true⟩)
    (v0 := (25,17)) (v1 := (12,12)) (v2 := (12,20)) (v3 := (14,14)) (v4 := (25,17)) (v5 := (7,7)) (v6 := (41,25)) (v7 := (31,31)) (v8 := (19,19)) (v9 := (27,27)) (v10 := (7,7)) (v11 := (14,6)) (v12 := (4,4)) (v13 := (6,6)) (v14 := (0,0))
    part_116_0 part_116_1 part_116_2 part_116_3 part_116_4 part_116_5 part_116_6 part_116_7 part_116_8 part_116_9 part_116_10 part_116_11 part_116_12 part_116_13 part_116_14

theorem group_14 : total BKWLatinSevenData2.terms14 chunk = (1320,1000) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_112) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_113) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_114) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_115) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_116) (BKWLatinSevenFirstTable.total_done chunk)))))

end MathPapers.Combinatorics.BKWLatinSevenCount14
