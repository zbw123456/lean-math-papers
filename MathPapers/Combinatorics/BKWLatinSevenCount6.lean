import MathPapers.Combinatorics.BKWLatinSevenCount5

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount6

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_48 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (252,220) := by
  have part_48_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (12,12) := by decide
  have part_48_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (15,15) := by decide
  have part_48_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (14,14) := by decide
  have part_48_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (18,10) := by decide
  have part_48_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (29,21) := by decide
  have part_48_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (0,0) := by decide
  have part_48_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (34,26) := by decide
  have part_48_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (10,10) := by decide
  have part_48_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (12,12) := by decide
  have part_48_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (23,31) := by decide
  have part_48_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (23,23) := by decide
  have part_48_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (27,19) := by decide
  have part_48_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (18,18) := by decide
  have part_48_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (7,7) := by decide
  have part_48_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩) = (10,2) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663187746960,532056254725984,true⟩)
    (v0 := (12,12)) (v1 := (15,15)) (v2 := (14,14)) (v3 := (18,10)) (v4 := (29,21)) (v5 := (0,0)) (v6 := (34,26)) (v7 := (10,10)) (v8 := (12,12)) (v9 := (23,31)) (v10 := (23,23)) (v11 := (27,19)) (v12 := (18,18)) (v13 := (7,7)) (v14 := (10,2))
    part_48_0 part_48_1 part_48_2 part_48_3 part_48_4 part_48_5 part_48_6 part_48_7 part_48_8 part_48_9 part_48_10 part_48_11 part_48_12 part_48_13 part_48_14

theorem row_49 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (284,188) := by
  have part_49_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (17,17) := by decide
  have part_49_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (15,15) := by decide
  have part_49_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (11,11) := by decide
  have part_49_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (28,12) := by decide
  have part_49_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (0,0) := by decide
  have part_49_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (18,10) := by decide
  have part_49_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (5,5) := by decide
  have part_49_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (17,9) := by decide
  have part_49_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (12,12) := by decide
  have part_49_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (20,20) := by decide
  have part_49_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (39,15) := by decide
  have part_49_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (28,20) := by decide
  have part_49_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (37,29) := by decide
  have part_49_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (15,7) := by decide
  have part_49_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩) = (22,6) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663187243024,532056255733856,false⟩)
    (v0 := (17,17)) (v1 := (15,15)) (v2 := (11,11)) (v3 := (28,12)) (v4 := (0,0)) (v5 := (18,10)) (v6 := (5,5)) (v7 := (17,9)) (v8 := (12,12)) (v9 := (20,20)) (v10 := (39,15)) (v11 := (28,20)) (v12 := (37,29)) (v13 := (15,7)) (v14 := (22,6))
    part_49_0 part_49_1 part_49_2 part_49_3 part_49_4 part_49_5 part_49_6 part_49_7 part_49_8 part_49_9 part_49_10 part_49_11 part_49_12 part_49_13 part_49_14

theorem row_50 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (264,200) := by
  have part_50_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (26,26) := by decide
  have part_50_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (21,21) := by decide
  have part_50_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (12,12) := by decide
  have part_50_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (42,26) := by decide
  have part_50_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (7,7) := by decide
  have part_50_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (21,5) := by decide
  have part_50_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (11,11) := by decide
  have part_50_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (27,19) := by decide
  have part_50_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (13,13) := by decide
  have part_50_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (22,14) := by decide
  have part_50_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (7,7) := by decide
  have part_50_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (15,7) := by decide
  have part_50_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (17,17) := by decide
  have part_50_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (6,6) := by decide
  have part_50_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩) = (17,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663056154640,532056517910624,true⟩)
    (v0 := (26,26)) (v1 := (21,21)) (v2 := (12,12)) (v3 := (42,26)) (v4 := (7,7)) (v5 := (21,5)) (v6 := (11,11)) (v7 := (27,19)) (v8 := (13,13)) (v9 := (22,14)) (v10 := (7,7)) (v11 := (15,7)) (v12 := (17,17)) (v13 := (6,6)) (v14 := (17,9))
    part_50_0 part_50_1 part_50_2 part_50_3 part_50_4 part_50_5 part_50_6 part_50_7 part_50_8 part_50_9 part_50_10 part_50_11 part_50_12 part_50_13 part_50_14

theorem row_51 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (264,200) := by
  have part_51_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (8,8) := by decide
  have part_51_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (22,6) := by decide
  have part_51_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (12,12) := by decide
  have part_51_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (15,7) := by decide
  have part_51_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (27,19) := by decide
  have part_51_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (0,0) := by decide
  have part_51_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (34,26) := by decide
  have part_51_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (14,22) := by decide
  have part_51_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (8,8) := by decide
  have part_51_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (26,26) := by decide
  have part_51_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (26,26) := by decide
  have part_51_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (46,14) := by decide
  have part_51_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (12,12) := by decide
  have part_51_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (7,7) := by decide
  have part_51_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩) = (7,7) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935814201488,549511001816928,false⟩)
    (v0 := (8,8)) (v1 := (22,6)) (v2 := (12,12)) (v3 := (15,7)) (v4 := (27,19)) (v5 := (0,0)) (v6 := (34,26)) (v7 := (14,22)) (v8 := (8,8)) (v9 := (26,26)) (v10 := (26,26)) (v11 := (46,14)) (v12 := (12,12)) (v13 := (7,7)) (v14 := (7,7))
    part_51_0 part_51_1 part_51_2 part_51_3 part_51_4 part_51_5 part_51_6 part_51_7 part_51_8 part_51_9 part_51_10 part_51_11 part_51_12 part_51_13 part_51_14

theorem row_52 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (252,220) := by
  have part_52_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (25,25) := by decide
  have part_52_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (0,0) := by decide
  have part_52_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (20,20) := by decide
  have part_52_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (23,15) := by decide
  have part_52_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (0,0) := by decide
  have part_52_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (19,11) := by decide
  have part_52_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (5,5) := by decide
  have part_52_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (21,21) := by decide
  have part_52_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (13,13) := by decide
  have part_52_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (20,20) := by decide
  have part_52_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (24,24) := by decide
  have part_52_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (22,22) := by decide
  have part_52_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (32,24) := by decide
  have part_52_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (13,13) := by decide
  have part_52_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩) = (15,7) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935813697552,549511002824800,true⟩)
    (v0 := (25,25)) (v1 := (0,0)) (v2 := (20,20)) (v3 := (23,15)) (v4 := (0,0)) (v5 := (19,11)) (v6 := (5,5)) (v7 := (21,21)) (v8 := (13,13)) (v9 := (20,20)) (v10 := (24,24)) (v11 := (22,22)) (v12 := (32,24)) (v13 := (13,13)) (v14 := (15,7))
    part_52_0 part_52_1 part_52_2 part_52_3 part_52_4 part_52_5 part_52_6 part_52_7 part_52_8 part_52_9 part_52_10 part_52_11 part_52_12 part_52_13 part_52_14

theorem row_53 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (244,212) := by
  have part_53_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (38,38) := by decide
  have part_53_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (0,0) := by decide
  have part_53_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (18,18) := by decide
  have part_53_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (40,16) := by decide
  have part_53_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (6,6) := by decide
  have part_53_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (20,4) := by decide
  have part_53_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (10,10) := by decide
  have part_53_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (34,26) := by decide
  have part_53_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (14,14) := by decide
  have part_53_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (18,18) := by decide
  have part_53_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (3,11) := by decide
  have part_53_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (10,10) := by decide
  have part_53_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (14,22) := by decide
  have part_53_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (6,6) := by decide
  have part_53_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩) = (13,13) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8935682609168,549511265001568,false⟩)
    (v0 := (38,38)) (v1 := (0,0)) (v2 := (18,18)) (v3 := (40,16)) (v4 := (6,6)) (v5 := (20,4)) (v6 := (10,10)) (v7 := (34,26)) (v8 := (14,14)) (v9 := (18,18)) (v10 := (3,11)) (v11 := (10,10)) (v12 := (14,22)) (v13 := (6,6)) (v14 := (13,13))
    part_53_0 part_53_1 part_53_2 part_53_3 part_53_4 part_53_5 part_53_6 part_53_7 part_53_8 part_53_9 part_53_10 part_53_11 part_53_12 part_53_13 part_53_14

theorem row_54 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (256,256) := by
  have part_54_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (12,4) := by decide
  have part_54_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (24,8) := by decide
  have part_54_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (12,4) := by decide
  have part_54_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (0,0) := by decide
  have part_54_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (28,28) := by decide
  have part_54_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (24,56) := by decide
  have part_54_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (28,28) := by decide
  have part_54_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (0,0) := by decide
  have part_54_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (0,0) := by decide
  have part_54_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (8,24) := by decide
  have part_54_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (0,0) := by decide
  have part_54_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (8,24) := by decide
  have part_54_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (28,28) := by decide
  have part_54_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (63,31) := by decide
  have part_54_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩) = (21,21) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140789036385296,285804557449312,false⟩)
    (v0 := (12,4)) (v1 := (24,8)) (v2 := (12,4)) (v3 := (0,0)) (v4 := (28,28)) (v5 := (24,56)) (v6 := (28,28)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (8,24)) (v10 := (0,0)) (v11 := (8,24)) (v12 := (28,28)) (v13 := (63,31)) (v14 := (21,21))
    part_54_0 part_54_1 part_54_2 part_54_3 part_54_4 part_54_5 part_54_6 part_54_7 part_54_8 part_54_9 part_54_10 part_54_11 part_54_12 part_54_13 part_54_14

theorem row_55 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (240,240) := by
  have part_55_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (11,3) := by decide
  have part_55_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (13,13) := by decide
  have part_55_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (24,16) := by decide
  have part_55_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (0,0) := by decide
  have part_55_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (40,40) := by decide
  have part_55_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (10,18) := by decide
  have part_55_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (22,30) := by decide
  have part_55_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (0,0) := by decide
  have part_55_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (0,0) := by decide
  have part_55_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (16,24) := by decide
  have part_55_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (0,0) := by decide
  have part_55_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (16,24) := by decide
  have part_55_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (40,40) := by decide
  have part_55_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (31,23) := by decide
  have part_55_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩) = (17,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140823396107280,285735838005344,true⟩)
    (v0 := (11,3)) (v1 := (13,13)) (v2 := (24,16)) (v3 := (0,0)) (v4 := (40,40)) (v5 := (10,18)) (v6 := (22,30)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (16,24)) (v10 := (0,0)) (v11 := (16,24)) (v12 := (40,40)) (v13 := (31,23)) (v14 := (17,9))
    part_55_0 part_55_1 part_55_2 part_55_3 part_55_4 part_55_5 part_55_6 part_55_7 part_55_8 part_55_9 part_55_10 part_55_11 part_55_12 part_55_13 part_55_14

theorem group_6 : total BKWLatinSevenData2.terms6 chunk = (2056,1736) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_48) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_49) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_50) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_51) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_52) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_53) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_54) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_55) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount6
