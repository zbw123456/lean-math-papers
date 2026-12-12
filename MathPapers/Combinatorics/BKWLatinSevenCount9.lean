import MathPapers.Combinatorics.BKWLatinSevenCount8

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCount9

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem row_72 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (232,232) := by
  have part_72_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (10,10) := by decide
  have part_72_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (13,13) := by decide
  have part_72_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (21,13) := by decide
  have part_72_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (16,24) := by decide
  have part_72_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (2,10) := by decide
  have part_72_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (25,33) := by decide
  have part_72_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (25,17) := by decide
  have part_72_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (0,0) := by decide
  have part_72_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (0,0) := by decide
  have part_72_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (16,16) := by decide
  have part_72_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (0,0) := by decide
  have part_72_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (33,41) := by decide
  have part_72_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (21,5) := by decide
  have part_72_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (33,25) := by decide
  have part_72_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩) = (17,25) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141029554552976,285323521113952,true⟩)
    (v0 := (10,10)) (v1 := (13,13)) (v2 := (21,13)) (v3 := (16,24)) (v4 := (2,10)) (v5 := (25,33)) (v6 := (25,17)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (16,16)) (v10 := (0,0)) (v11 := (33,41)) (v12 := (21,5)) (v13 := (33,25)) (v14 := (17,25))
    part_72_0 part_72_1 part_72_2 part_72_3 part_72_4 part_72_5 part_72_6 part_72_7 part_72_8 part_72_9 part_72_10 part_72_11 part_72_12 part_72_13 part_72_14

theorem row_73 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (252,220) := by
  have part_73_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (24,24) := by decide
  have part_73_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (13,13) := by decide
  have part_73_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (22,22) := by decide
  have part_73_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (15,15) := by decide
  have part_73_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (5,5) := by decide
  have part_73_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (12,12) := by decide
  have part_73_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (18,18) := by decide
  have part_73_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (0,0) := by decide
  have part_73_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (0,0) := by decide
  have part_73_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (22,22) := by decide
  have part_73_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (0,0) := by decide
  have part_73_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (52,36) := by decide
  have part_73_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (11,11) := by decide
  have part_73_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (33,25) := by decide
  have part_73_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩) = (25,17) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141013574254736,285355481710432,false⟩)
    (v0 := (24,24)) (v1 := (13,13)) (v2 := (22,22)) (v3 := (15,15)) (v4 := (5,5)) (v5 := (12,12)) (v6 := (18,18)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (22,22)) (v10 := (0,0)) (v11 := (52,36)) (v12 := (11,11)) (v13 := (33,25)) (v14 := (25,17))
    part_73_0 part_73_1 part_73_2 part_73_3 part_73_4 part_73_5 part_73_6 part_73_7 part_73_8 part_73_9 part_73_10 part_73_11 part_73_12 part_73_13 part_73_14

theorem row_74 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (252,220) := by
  have part_74_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (39,39) := by decide
  have part_74_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (18,18) := by decide
  have part_74_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (30,30) := by decide
  have part_74_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (32,32) := by decide
  have part_74_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (5,5) := by decide
  have part_74_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (13,13) := by decide
  have part_74_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (19,19) := by decide
  have part_74_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (0,0) := by decide
  have part_74_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (0,0) := by decide
  have part_74_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (0,0) := by decide
  have part_74_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (0,0) := by decide
  have part_74_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (20,20) := by decide
  have part_74_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (6,6) := by decide
  have part_74_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (43,27) := by decide
  have part_74_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩) = (27,11) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141013445247120,285355739725664,true⟩)
    (v0 := (39,39)) (v1 := (18,18)) (v2 := (30,30)) (v3 := (32,32)) (v4 := (5,5)) (v5 := (13,13)) (v6 := (19,19)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (20,20)) (v12 := (6,6)) (v13 := (43,27)) (v14 := (27,11))
    part_74_0 part_74_1 part_74_2 part_74_3 part_74_4 part_74_5 part_74_6 part_74_7 part_74_8 part_74_9 part_74_10 part_74_11 part_74_12 part_74_13 part_74_14

theorem row_75 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (248,248) := by
  have part_75_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (41,49) := by decide
  have part_75_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (25,17) := by decide
  have part_75_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (25,25) := by decide
  have part_75_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (19,35) := by decide
  have part_75_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (6,6) := by decide
  have part_75_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (35,27) := by decide
  have part_75_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (31,23) := by decide
  have part_75_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (0,0) := by decide
  have part_75_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (0,0) := by decide
  have part_75_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (21,21) := by decide
  have part_75_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (0,0) := by decide
  have part_75_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (6,22) := by decide
  have part_75_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (5,5) := by decide
  have part_75_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (34,18) := by decide
  have part_75_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141013444222992,285355741773920,false⟩)
    (v0 := (41,49)) (v1 := (25,17)) (v2 := (25,25)) (v3 := (19,35)) (v4 := (6,6)) (v5 := (35,27)) (v6 := (31,23)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (21,21)) (v10 := (0,0)) (v11 := (6,22)) (v12 := (5,5)) (v13 := (34,18)) (v14 := (0,0))
    part_75_0 part_75_1 part_75_2 part_75_3 part_75_4 part_75_5 part_75_6 part_75_7 part_75_8 part_75_9 part_75_10 part_75_11 part_75_12 part_75_13 part_75_14

theorem row_76 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (252,220) := by
  have part_76_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (38,46) := by decide
  have part_76_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (17,17) := by decide
  have part_76_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (32,24) := by decide
  have part_76_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (16,32) := by decide
  have part_76_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (5,5) := by decide
  have part_76_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (39,23) := by decide
  have part_76_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (32,16) := by decide
  have part_76_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (0,0) := by decide
  have part_76_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (0,0) := by decide
  have part_76_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (26,26) := by decide
  have part_76_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (0,0) := by decide
  have part_76_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (12,12) := by decide
  have part_76_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (6,6) := by decide
  have part_76_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (29,13) := by decide
  have part_76_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141013442142224,285355745935456,true⟩)
    (v0 := (38,46)) (v1 := (17,17)) (v2 := (32,24)) (v3 := (16,32)) (v4 := (5,5)) (v5 := (39,23)) (v6 := (32,16)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (26,26)) (v10 := (0,0)) (v11 := (12,12)) (v12 := (6,6)) (v13 := (29,13)) (v14 := (0,0))
    part_76_0 part_76_1 part_76_2 part_76_3 part_76_4 part_76_5 part_76_6 part_76_7 part_76_8 part_76_9 part_76_10 part_76_11 part_76_12 part_76_13 part_76_14

theorem row_77 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (244,212) := by
  have part_77_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (51,35) := by decide
  have part_77_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (21,21) := by decide
  have part_77_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (35,27) := by decide
  have part_77_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (24,16) := by decide
  have part_77_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (2,10) := by decide
  have part_77_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (38,46) := by decide
  have part_77_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (24,24) := by decide
  have part_77_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (0,0) := by decide
  have part_77_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (0,0) := by decide
  have part_77_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (17,9) := by decide
  have part_77_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (0,0) := by decide
  have part_77_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (6,6) := by decide
  have part_77_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (0,0) := by decide
  have part_77_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (26,18) := by decide
  have part_77_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141012643127312,285357343965280,false⟩)
    (v0 := (51,35)) (v1 := (21,21)) (v2 := (35,27)) (v3 := (24,16)) (v4 := (2,10)) (v5 := (38,46)) (v6 := (24,24)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (17,9)) (v10 := (0,0)) (v11 := (6,6)) (v12 := (0,0)) (v13 := (26,18)) (v14 := (0,0))
    part_77_0 part_77_1 part_77_2 part_77_3 part_77_4 part_77_5 part_77_6 part_77_7 part_77_8 part_77_9 part_77_10 part_77_11 part_77_12 part_77_13 part_77_14

theorem row_78 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (264,200) := by
  have part_78_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (40,24) := by decide
  have part_78_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (57,33) := by decide
  have part_78_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (34,18) := by decide
  have part_78_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (45,29) := by decide
  have part_78_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (18,26) := by decide
  have part_78_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (2,10) := by decide
  have part_78_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (22,30) := by decide
  have part_78_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (0,0) := by decide
  have part_78_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (0,0) := by decide
  have part_78_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (22,6) := by decide
  have part_78_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (0,0) := by decide
  have part_78_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (6,6) := by decide
  have part_78_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (12,12) := by decide
  have part_78_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (6,6) := by decide
  have part_78_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩) = (0,0) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨140774004006928,285834622206048,true⟩)
    (v0 := (40,24)) (v1 := (57,33)) (v2 := (34,18)) (v3 := (45,29)) (v4 := (18,26)) (v5 := (2,10)) (v6 := (22,30)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (22,6)) (v10 := (0,0)) (v11 := (6,6)) (v12 := (12,12)) (v13 := (6,6)) (v14 := (0,0))
    part_78_0 part_78_1 part_78_2 part_78_3 part_78_4 part_78_5 part_78_6 part_78_7 part_78_8 part_78_9 part_78_10 part_78_11 part_78_12 part_78_13 part_78_14

theorem row_79 : total BKWLatinSevenFirstTable.entries (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (212,244) := by
  have part_79_0 : total BKWLatinSevenEarly0.entriesGroup0 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (40,40) := by decide
  have part_79_1 : total BKWLatinSevenEarly0.entriesGroup1 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (23,23) := by decide
  have part_79_2 : total BKWLatinSevenEarly1.entriesGroup2 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (32,32) := by decide
  have part_79_3 : total BKWLatinSevenEarly1.entriesGroup3 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (18,34) := by decide
  have part_79_4 : total BKWLatinSevenEarly2.entriesGroup4 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (5,5) := by decide
  have part_79_5 : total BKWLatinSevenEarly2.entriesGroup5 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (8,16) := by decide
  have part_79_6 : total BKWLatinSevenEarly3.entriesGroup6 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (16,24) := by decide
  have part_79_7 : total BKWLatinSevenEarly3.entriesGroup7 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (0,0) := by decide
  have part_79_8 : total BKWLatinSevenEarly4.entriesGroup8 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (0,0) := by decide
  have part_79_9 : total BKWLatinSevenEarly4.entriesGroup9 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (0,0) := by decide
  have part_79_10 : total BKWLatinSevenEarly5.entriesGroup10 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (0,0) := by decide
  have part_79_11 : total BKWLatinSevenEarly5.entriesGroup11 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (13,13) := by decide
  have part_79_12 : total BKWLatinSevenEarly6.entriesGroup12 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (13,13) := by decide
  have part_79_13 : total BKWLatinSevenEarly6.entriesGroup13 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (40,32) := by decide
  have part_79_14 : total BKWLatinSevenEarly7.entriesGroup14 (score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩) = (4,12) := by decide
  exact BKWLatinSevenFirstTable.combine_entries (f := score BKWLatinSevenTree.table ⟨141012912570512,285356805078880,false⟩)
    (v0 := (40,40)) (v1 := (23,23)) (v2 := (32,32)) (v3 := (18,34)) (v4 := (5,5)) (v5 := (8,16)) (v6 := (16,24)) (v7 := (0,0)) (v8 := (0,0)) (v9 := (0,0)) (v10 := (0,0)) (v11 := (13,13)) (v12 := (13,13)) (v13 := (40,32)) (v14 := (4,12))
    part_79_0 part_79_1 part_79_2 part_79_3 part_79_4 part_79_5 part_79_6 part_79_7 part_79_8 part_79_9 part_79_10 part_79_11 part_79_12 part_79_13 part_79_14

theorem group_9 : total BKWLatinSevenData2.terms9 chunk = (1956,1796) :=
  BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_72) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_73) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_74) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_75) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_76) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_77) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_78) (BKWLatinSevenFirstTable.total_step (BKWLatinSevenFirstTable.certify_row row_79) (BKWLatinSevenFirstTable.total_done chunk))))))))

end MathPapers.Combinatorics.BKWLatinSevenCount9
