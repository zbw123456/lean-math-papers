import MathPapers.Combinatorics.BKWLatinSevenLast3

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast4

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_64 : Pass BKWLatinSevenTree.table 2264 35
    (partners ⟨9347056813088,548688516593728,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_65 : Pass BKWLatinSevenTree.table 2299 36
    (partners ⟨9346925724704,548688778770496,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_66 : Pass BKWLatinSevenTree.table 2335 36
    (partners ⟨9346126709792,548690376800320,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_67 : Pass BKWLatinSevenTree.table 2371 36
    (partners ⟨18159125939232,531064378341440,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_68 : Pass BKWLatinSevenTree.table 2407 36
    (partners ⟨18159123858464,531064382502976,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_69 : Pass BKWLatinSevenTree.table 2443 38
    (partners ⟨18142344545312,531097941129280,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_70 : Pass BKWLatinSevenTree.table 2481 37
    (partners ⟨18142612964384,531097404291136,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_71 : Pass BKWLatinSevenTree.table 2518 36
    (partners ⟨18142481876000,531097666467904,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_8 : Pass BKWLatinSevenTree.table 2264 290 (pairs BKWLatinSevenData3.terms8 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_64 (pass_cons witness_65 (pass_cons witness_66 (pass_cons witness_67 (pass_cons witness_68 (pass_cons witness_69 (pass_cons witness_70 (pass_cons witness_71 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_72 : Pass BKWLatinSevenTree.table 2554 37
    (partners ⟨18142215537696,531098199144512,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_73 : Pass BKWLatinSevenTree.table 2591 35
    (partners ⟨70660810375328,426061009469248,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_74 : Pass BKWLatinSevenTree.table 2626 36
    (partners ⟨70644830077088,426092970065728,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_75 : Pass BKWLatinSevenTree.table 2662 36
    (partners ⟨70644701069472,426093228080960,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_76 : Pass BKWLatinSevenTree.table 2698 36
    (partners ⟨70644700045344,426093230129216,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_77 : Pass BKWLatinSevenTree.table 2734 36
    (partners ⟨70644697964576,426093234290752,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_78 : Pass BKWLatinSevenTree.table 2770 36
    (partners ⟨70643898949664,426094832320576,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_79 : Pass BKWLatinSevenTree.table 2806 35
    (partners ⟨70405259829280,426572110561344,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_9 : Pass BKWLatinSevenTree.table 2554 287 (pairs BKWLatinSevenData3.terms9 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_72 (pass_cons witness_73 (pass_cons witness_74 (pass_cons witness_75 (pass_cons witness_76 (pass_cons witness_77 (pass_cons witness_78 (pass_cons witness_79 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast4
