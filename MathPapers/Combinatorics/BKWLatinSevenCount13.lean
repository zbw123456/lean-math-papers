import MathPapers.Combinatorics.BKWLatinSevenCount12

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount13

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_104 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (212,244) := by
  have part_104_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (14,22) := by decide
  have part_104_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (16,16) := by decide
  have part_104_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (34,18) := by decide
  have part_104_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (16,8) := by decide
  have part_104_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (6,6) := by decide
  have part_104_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (40,56) := by decide
  have part_104_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (30,38) := by decide
  have part_104_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (14,14) := by decide
  have part_104_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (23,31) := by decide
  have part_104_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (9,17) := by decide
  have part_104_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (10,18) := by decide
  have part_104_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (0,0) := by decide
  have part_104_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (0,0) := by decide
  have part_104_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (0,0) := by decide
  have part_104_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867399536656,531647831146592,true⟩)
    (v0 := (14,22)) (v1 := (16,16)) (v2 := (34,18)) (v3 := (16,8)) (v4 := (6,6)) (v5 := (40,56)) (v6 := (30,38)) (v7 := (14,14)) (v8 := (23,31)) (v9 := (9,17)) (v10 := (10,18)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_104_0 part_104_1 part_104_2 part_104_3 part_104_4 part_104_5 part_104_6 part_104_7 part_104_8 part_104_9 part_104_10 part_104_11 part_104_12 part_104_13 part_104_14

theorem row_105 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (200,264) := by
  have part_105_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (12,12) := by decide
  have part_105_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (18,18) := by decide
  have part_105_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (25,9) := by decide
  have part_105_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (38,22) := by decide
  have part_105_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (25,25) := by decide
  have part_105_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (3,11) := by decide
  have part_105_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (23,47) := by decide
  have part_105_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (22,38) := by decide
  have part_105_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (16,48) := by decide
  have part_105_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (6,22) := by decide
  have part_105_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (12,12) := by decide
  have part_105_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (0,0) := by decide
  have part_105_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (0,0) := by decide
  have part_105_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (0,0) := by decide
  have part_105_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17628760416272,532125109387360,false⟩)
    (v0 := (12,12)) (v1 := (18,18)) (v2 := (25,9)) (v3 := (38,22)) (v4 := (25,25)) (v5 := (3,11)) (v6 := (23,47)) (v7 := (22,38)) (v8 := (16,48)) (v9 := (6,22)) (v10 := (12,12)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_105_0 part_105_1 part_105_2 part_105_3 part_105_4 part_105_5 part_105_6 part_105_7 part_105_8 part_105_9 part_105_10 part_105_11 part_105_12 part_105_13 part_105_14

theorem row_106 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (244,212) := by
  have part_106_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (18,18) := by decide
  have part_106_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (25,25) := by decide
  have part_106_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (21,21) := by decide
  have part_106_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (28,20) := by decide
  have part_106_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (7,7) := by decide
  have part_106_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (18,10) := by decide
  have part_106_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (23,15) := by decide
  have part_106_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (19,19) := by decide
  have part_106_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (4,4) := by decide
  have part_106_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (23,15) := by decide
  have part_106_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (20,12) := by decide
  have part_106_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (13,13) := by decide
  have part_106_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (4,4) := by decide
  have part_106_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (14,14) := by decide
  have part_106_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩) = (7,15) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867668979856,531647292260192,true⟩)
    (v0 := (18,18)) (v1 := (25,25)) (v2 := (21,21)) (v3 := (28,20)) (v4 := (7,7)) (v5 := (18,10)) (v6 := (23,15)) (v7 := (19,19)) (v8 := (4,4)) (v9 := (23,15)) (v10 := (20,12)) (v11 := (13,13)) (v12 := (4,4)) (v13 := (14,14)) (v14 := (7,15))
    part_106_0 part_106_1 part_106_2 part_106_3 part_106_4 part_106_5 part_106_6 part_106_7 part_106_8 part_106_9 part_106_10 part_106_11 part_106_12 part_106_13 part_106_14

theorem row_107 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (244,212) := by
  have part_107_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (15,23) := by decide
  have part_107_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (32,24) := by decide
  have part_107_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (22,14) := by decide
  have part_107_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (24,16) := by decide
  have part_107_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (13,13) := by decide
  have part_107_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (37,29) := by decide
  have part_107_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (28,20) := by decide
  have part_107_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (25,17) := by decide
  have part_107_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (12,20) := by decide
  have part_107_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (13,13) := by decide
  have part_107_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (23,23) := by decide
  have part_107_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (0,0) := by decide
  have part_107_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (0,0) := by decide
  have part_107_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (0,0) := by decide
  have part_107_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867667955728,531647294308448,false⟩)
    (v0 := (15,23)) (v1 := (32,24)) (v2 := (22,14)) (v3 := (24,16)) (v4 := (13,13)) (v5 := (37,29)) (v6 := (28,20)) (v7 := (25,17)) (v8 := (12,20)) (v9 := (13,13)) (v10 := (23,23)) (v11 := (0,0)) (v12 := (0,0)) (v13 := (0,0)) (v14 := (0,0))
    part_107_0 part_107_1 part_107_2 part_107_3 part_107_4 part_107_5 part_107_6 part_107_7 part_107_8 part_107_9 part_107_10 part_107_11 part_107_12 part_107_13 part_107_14

theorem row_108 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (264,200) := by
  have part_108_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (27,27) := by decide
  have part_108_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (10,10) := by decide
  have part_108_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (21,13) := by decide
  have part_108_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (11,3) := by decide
  have part_108_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (14,14) := by decide
  have part_108_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (21,21) := by decide
  have part_108_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (26,26) := by decide
  have part_108_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (16,8) := by decide
  have part_108_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (22,14) := by decide
  have part_108_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (23,23) := by decide
  have part_108_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (34,18) := by decide
  have part_108_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (10,2) := by decide
  have part_108_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (15,7) := by decide
  have part_108_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (14,14) := by decide
  have part_108_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867603451920,531647423316064,true⟩)
    (v0 := (27,27)) (v1 := (10,10)) (v2 := (21,13)) (v3 := (11,3)) (v4 := (14,14)) (v5 := (21,21)) (v6 := (26,26)) (v7 := (16,8)) (v8 := (22,14)) (v9 := (23,23)) (v10 := (34,18)) (v11 := (10,2)) (v12 := (15,7)) (v13 := (14,14)) (v14 := (0,0))
    part_108_0 part_108_1 part_108_2 part_108_3 part_108_4 part_108_5 part_108_6 part_108_7 part_108_8 part_108_9 part_108_10 part_108_11 part_108_12 part_108_13 part_108_14

theorem row_109 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (200,264) := by
  have part_109_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (20,28) := by decide
  have part_109_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (6,6) := by decide
  have part_109_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (27,27) := by decide
  have part_109_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (7,7) := by decide
  have part_109_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (5,5) := by decide
  have part_109_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (17,57) := by decide
  have part_109_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (18,18) := by decide
  have part_109_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (17,17) := by decide
  have part_109_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (20,20) := by decide
  have part_109_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (20,28) := by decide
  have part_109_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (15,15) := by decide
  have part_109_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (7,7) := by decide
  have part_109_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (0,0) := by decide
  have part_109_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (21,29) := by decide
  have part_109_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17867337113616,531647955992672,false⟩)
    (v0 := (20,28)) (v1 := (6,6)) (v2 := (27,27)) (v3 := (7,7)) (v4 := (5,5)) (v5 := (17,57)) (v6 := (18,18)) (v7 := (17,17)) (v8 := (20,20)) (v9 := (20,28)) (v10 := (15,15)) (v11 := (7,7)) (v12 := (0,0)) (v13 := (21,29)) (v14 := (0,0))
    part_109_0 part_109_1 part_109_2 part_109_3 part_109_4 part_109_5 part_109_6 part_109_7 part_109_8 part_109_9 part_109_10 part_109_11 part_109_12 part_109_13 part_109_14

theorem row_110 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (212,244) := by
  have part_110_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (9,17) := by decide
  have part_110_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (25,25) := by decide
  have part_110_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (20,20) := by decide
  have part_110_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (13,13) := by decide
  have part_110_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (23,23) := by decide
  have part_110_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (3,11) := by decide
  have part_110_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (24,24) := by decide
  have part_110_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (28,20) := by decide
  have part_110_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (11,27) := by decide
  have part_110_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (31,31) := by decide
  have part_110_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (3,11) := by decide
  have part_110_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (5,5) := by decide
  have part_110_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (11,11) := by decide
  have part_110_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (6,6) := by decide
  have part_110_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17628697993232,532125234233440,true⟩)
    (v0 := (9,17)) (v1 := (25,25)) (v2 := (20,20)) (v3 := (13,13)) (v4 := (23,23)) (v5 := (3,11)) (v6 := (24,24)) (v7 := (28,20)) (v8 := (11,27)) (v9 := (31,31)) (v10 := (3,11)) (v11 := (5,5)) (v12 := (11,11)) (v13 := (6,6)) (v14 := (0,0))
    part_110_0 part_110_1 part_110_2 part_110_3 part_110_4 part_110_5 part_110_6 part_110_7 part_110_8 part_110_9 part_110_10 part_110_11 part_110_12 part_110_13 part_110_14

theorem row_111 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (264,200) := by
  have part_111_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (12,12) := by decide
  have part_111_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (19,27) := by decide
  have part_111_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (26,34) := by decide
  have part_111_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (33,25) := by decide
  have part_111_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (32,8) := by decide
  have part_111_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (0,0) := by decide
  have part_111_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (38,14) := by decide
  have part_111_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (26,18) := by decide
  have part_111_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (4,4) := by decide
  have part_111_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (34,18) := by decide
  have part_111_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (14,14) := by decide
  have part_111_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (0,0) := by decide
  have part_111_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (12,12) := by decide
  have part_111_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (0,0) := by decide
  have part_111_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩) = (14,14) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨17663121162384,532056387895136,false⟩)
    (v0 := (12,12)) (v1 := (19,27)) (v2 := (26,34)) (v3 := (33,25)) (v4 := (32,8)) (v5 := (0,0)) (v6 := (38,14)) (v7 := (26,18)) (v8 := (4,4)) (v9 := (34,18)) (v10 := (14,14)) (v11 := (0,0)) (v12 := (12,12)) (v13 := (0,0)) (v14 := (14,14))
    part_111_0 part_111_1 part_111_2 part_111_3 part_111_4 part_111_5 part_111_6 part_111_7 part_111_8 part_111_9 part_111_10 part_111_11 part_111_12 part_111_13 part_111_14

theorem group_13 : total BKWLatinSevenData2.terms13 chunk = (1840,1840) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_104) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_105) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_106) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_107) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_108) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_109) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_110) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_111) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount13
