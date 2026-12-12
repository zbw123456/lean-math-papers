import MathPapers.Combinatorics.BKWLatinSevenCount0

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount1

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_8 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (212,244) := by
  have part_8_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (0,0) := by decide
  have part_8_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (11,3) := by decide
  have part_8_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (6,6) := by decide
  have part_8_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (0,0) := by decide
  have part_8_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (34,42) := by decide
  have part_8_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (7,7) := by decide
  have part_8_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (18,18) := by decide
  have part_8_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (13,13) := by decide
  have part_8_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (35,27) := by decide
  have part_8_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (11,11) := by decide
  have part_8_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (19,27) := by decide
  have part_8_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (14,22) := by decide
  have part_8_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (16,32) := by decide
  have part_8_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (27,27) := by decide
  have part_8_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩) = (1,9) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8950714467344,549481201285216,false⟩)
    (v0 := (0,0)) (v1 := (11,3)) (v2 := (6,6)) (v3 := (0,0)) (v4 := (34,42)) (v5 := (7,7)) (v6 := (18,18)) (v7 := (13,13)) (v8 := (35,27)) (v9 := (11,11)) (v10 := (19,27)) (v11 := (14,22)) (v12 := (16,32)) (v13 := (27,27)) (v14 := (1,9))
    part_8_0 part_8_1 part_8_2 part_8_3 part_8_4 part_8_5 part_8_6 part_8_7 part_8_8 part_8_9 part_8_10 part_8_11 part_8_12 part_8_13 part_8_14

theorem row_9 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (252,220) := by
  have part_9_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (20,20) := by decide
  have part_9_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (20,4) := by decide
  have part_9_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (0,0) := by decide
  have part_9_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (19,19) := by decide
  have part_9_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (23,23) := by decide
  have part_9_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (14,14) := by decide
  have part_9_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (17,17) := by decide
  have part_9_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (18,18) := by decide
  have part_9_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (19,19) := by decide
  have part_9_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (7,7) := by decide
  have part_9_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (25,25) := by decide
  have part_9_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (25,9) := by decide
  have part_9_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (21,21) := by decide
  have part_9_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (19,19) := by decide
  have part_9_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩) = (5,5) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8933935154192,549514759911520,true⟩)
    (v0 := (20,20)) (v1 := (20,4)) (v2 := (0,0)) (v3 := (19,19)) (v4 := (23,23)) (v5 := (14,14)) (v6 := (17,17)) (v7 := (18,18)) (v8 := (19,19)) (v9 := (7,7)) (v10 := (25,25)) (v11 := (25,9)) (v12 := (21,21)) (v13 := (19,19)) (v14 := (5,5))
    part_9_0 part_9_1 part_9_2 part_9_3 part_9_4 part_9_5 part_9_6 part_9_7 part_9_8 part_9_9 part_9_10 part_9_11 part_9_12 part_9_13 part_9_14

theorem row_10 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (252,220) := by
  have part_10_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (7,15) := by decide
  have part_10_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (3,11) := by decide
  have part_10_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (0,0) := by decide
  have part_10_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (14,14) := by decide
  have part_10_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (28,20) := by decide
  have part_10_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (16,16) := by decide
  have part_10_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (28,20) := by decide
  have part_10_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (19,19) := by decide
  have part_10_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (21,21) := by decide
  have part_10_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (6,6) := by decide
  have part_10_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (38,22) := by decide
  have part_10_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (11,11) := by decide
  have part_10_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (25,17) := by decide
  have part_10_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (31,23) := by decide
  have part_10_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩) = (5,5) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨8831661245456,549719307728992,false⟩)
    (v0 := (7,15)) (v1 := (3,11)) (v2 := (0,0)) (v3 := (14,14)) (v4 := (28,20)) (v5 := (16,16)) (v6 := (28,20)) (v7 := (19,19)) (v8 := (21,21)) (v9 := (6,6)) (v10 := (38,22)) (v11 := (11,11)) (v12 := (25,17)) (v13 := (31,23)) (v14 := (5,5))
    part_10_0 part_10_1 part_10_2 part_10_3 part_10_4 part_10_5 part_10_6 part_10_7 part_10_8 part_10_9 part_10_10 part_10_11 part_10_12 part_10_13 part_10_14

theorem row_11 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (252,220) := by
  have part_11_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (0,0) := by decide
  have part_11_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (7,7) := by decide
  have part_11_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (0,0) := by decide
  have part_11_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (10,10) := by decide
  have part_11_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (7,7) := by decide
  have part_11_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (19,11) := by decide
  have part_11_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (0,0) := by decide
  have part_11_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (12,4) := by decide
  have part_11_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (59,43) := by decide
  have part_11_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (18,10) := by decide
  have part_11_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (32,40) := by decide
  have part_11_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (24,16) := by decide
  have part_11_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (26,34) := by decide
  have part_11_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (38,38) := by decide
  have part_11_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35235920121872,496910789976160,true⟩)
    (v0 := (0,0)) (v1 := (7,7)) (v2 := (0,0)) (v3 := (10,10)) (v4 := (7,7)) (v5 := (19,11)) (v6 := (0,0)) (v7 := (12,4)) (v8 := (59,43)) (v9 := (18,10)) (v10 := (32,40)) (v11 := (24,16)) (v12 := (26,34)) (v13 := (38,38)) (v14 := (0,0))
    part_11_0 part_11_1 part_11_2 part_11_3 part_11_4 part_11_5 part_11_6 part_11_7 part_11_8 part_11_9 part_11_10 part_11_11 part_11_12 part_11_13 part_11_14

theorem row_12 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (220,252) := by
  have part_12_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (0,0) := by decide
  have part_12_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (0,0) := by decide
  have part_12_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (7,15) := by decide
  have part_12_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (0,0) := by decide
  have part_12_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (37,45) := by decide
  have part_12_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (14,14) := by decide
  have part_12_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (0,0) := by decide
  have part_12_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (18,18) := by decide
  have part_12_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (30,30) := by decide
  have part_12_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (23,23) := by decide
  have part_12_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (34,42) := by decide
  have part_12_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (26,34) := by decide
  have part_12_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (28,20) := by decide
  have part_12_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (3,11) := by decide
  have part_12_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35270280347792,496842069524320,true⟩)
    (v0 := (0,0)) (v1 := (0,0)) (v2 := (7,15)) (v3 := (0,0)) (v4 := (37,45)) (v5 := (14,14)) (v6 := (0,0)) (v7 := (18,18)) (v8 := (30,30)) (v9 := (23,23)) (v10 := (34,42)) (v11 := (26,34)) (v12 := (28,20)) (v13 := (3,11)) (v14 := (0,0))
    part_12_0 part_12_1 part_12_2 part_12_3 part_12_4 part_12_5 part_12_6 part_12_7 part_12_8 part_12_9 part_12_10 part_12_11 part_12_12 part_12_13 part_12_14

theorem row_13 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (220,252) := by
  have part_13_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (0,0) := by decide
  have part_13_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (11,11) := by decide
  have part_13_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (0,0) := by decide
  have part_13_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (7,15) := by decide
  have part_13_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (6,6) := by decide
  have part_13_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (7,7) := by decide
  have part_13_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (0,0) := by decide
  have part_13_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (25,17) := by decide
  have part_13_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (30,38) := by decide
  have part_13_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (21,21) := by decide
  have part_13_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (40,56) := by decide
  have part_13_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (29,21) := by decide
  have part_13_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (35,43) := by decide
  have part_13_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (9,17) := by decide
  have part_13_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨35270279843856,496842070532192,false⟩)
    (v0 := (0,0)) (v1 := (11,11)) (v2 := (0,0)) (v3 := (7,15)) (v4 := (6,6)) (v5 := (7,7)) (v6 := (0,0)) (v7 := (25,17)) (v8 := (30,38)) (v9 := (21,21)) (v10 := (40,56)) (v11 := (29,21)) (v12 := (35,43)) (v13 := (9,17)) (v14 := (0,0))
    part_13_0 part_13_1 part_13_2 part_13_3 part_13_4 part_13_5 part_13_6 part_13_7 part_13_8 part_13_9 part_13_10 part_13_11 part_13_12 part_13_13 part_13_14

theorem row_14 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (200,264) := by
  have part_14_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (0,0) := by decide
  have part_14_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (5,5) := by decide
  have part_14_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (5,5) := by decide
  have part_14_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (0,0) := by decide
  have part_14_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (11,19) := by decide
  have part_14_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (11,19) := by decide
  have part_14_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (28,28) := by decide
  have part_14_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (18,18) := by decide
  have part_14_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (22,22) := by decide
  have part_14_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (18,34) := by decide
  have part_14_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (24,24) := by decide
  have part_14_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (40,56) := by decide
  have part_14_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (6,6) := by decide
  have part_14_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (9,17) := by decide
  have part_14_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩) = (3,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9088159711376,549206310797152,false⟩)
    (v0 := (0,0)) (v1 := (5,5)) (v2 := (5,5)) (v3 := (0,0)) (v4 := (11,19)) (v5 := (11,19)) (v6 := (28,28)) (v7 := (18,18)) (v8 := (22,22)) (v9 := (18,34)) (v10 := (24,24)) (v11 := (40,56)) (v12 := (6,6)) (v13 := (9,17)) (v14 := (3,11))
    part_14_0 part_14_1 part_14_2 part_14_3 part_14_4 part_14_5 part_14_6 part_14_7 part_14_8 part_14_9 part_14_10 part_14_11 part_14_12 part_14_13 part_14_14

theorem row_15 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (220,252) := by
  have part_15_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (13,13) := by decide
  have part_15_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (0,0) := by decide
  have part_15_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (0,0) := by decide
  have part_15_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (14,14) := by decide
  have part_15_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (0,0) := by decide
  have part_15_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (7,7) := by decide
  have part_15_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (7,7) := by decide
  have part_15_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (21,21) := by decide
  have part_15_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (22,30) := by decide
  have part_15_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (14,30) := by decide
  have part_15_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (32,32) := by decide
  have part_15_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (40,40) := by decide
  have part_15_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (14,14) := by decide
  have part_15_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (23,31) := by decide
  have part_15_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩) = (13,13) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨9088159207440,549206311805024,true⟩)
    (v0 := (13,13)) (v1 := (0,0)) (v2 := (0,0)) (v3 := (14,14)) (v4 := (0,0)) (v5 := (7,7)) (v6 := (7,7)) (v7 := (21,21)) (v8 := (22,30)) (v9 := (14,30)) (v10 := (32,32)) (v11 := (40,40)) (v12 := (14,14)) (v13 := (23,31)) (v14 := (13,13))
    part_15_0 part_15_1 part_15_2 part_15_3 part_15_4 part_15_5 part_15_6 part_15_7 part_15_8 part_15_9 part_15_10 part_15_11 part_15_12 part_15_13 part_15_14

theorem group_1 : total BKWLatinSevenData2.terms1 chunk = (1828,1924) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_8) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_9) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_10) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_11) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_12) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_13) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_14) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_15) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount1
