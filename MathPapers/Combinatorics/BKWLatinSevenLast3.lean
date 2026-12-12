import MathPapers.Combinatorics.BKWLatinSevenLast2

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast3

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_48 : Pass BKWLatinSevenTree.table 1686 36
    (partners ⟨8935682607136,549511265005632,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_49 : Pass BKWLatinSevenTree.table 1722 36
    (partners ⟨70420292207648,426542045804608,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_50 : Pass BKWLatinSevenTree.table 1758 34
    (partners ⟨70454651929632,426473326360640,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_51 : Pass BKWLatinSevenTree.table 1792 34
    (partners ⟨9363037111328,548656555997248,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_52 : Pass BKWLatinSevenTree.table 1826 36
    (partners ⟨70523367212064,426335895795776,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_53 : Pass BKWLatinSevenTree.table 1862 36
    (partners ⟨70523365131296,426335899957312,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_54 : Pass BKWLatinSevenTree.table 1898 38
    (partners ⟨70506585818144,426369458583616,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_55 : Pass BKWLatinSevenTree.table 1936 36
    (partners ⟨70404311909408,426574006401088,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_6 : Pass BKWLatinSevenTree.table 1686 286 (pairs BKWLatinSevenData3.terms6 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_48 (pass_cons witness_49 (pass_cons witness_50 (pass_cons witness_51 (pass_cons witness_52 (pass_cons witness_53 (pass_cons witness_54 (pass_cons witness_55 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_56 : Pass BKWLatinSevenTree.table 1972 38
    (partners ⟨70506854237216,426368921745472,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_57 : Pass BKWLatinSevenTree.table 2010 37
    (partners ⟨70506723148832,426369183922240,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_58 : Pass BKWLatinSevenTree.table 2047 37
    (partners ⟨70506456810528,426369716598848,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_59 : Pass BKWLatinSevenTree.table 2084 36
    (partners ⟨70404182901792,426574264416320,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_60 : Pass BKWLatinSevenTree.table 2120 36
    (partners ⟨70438671631392,426505286957120,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_61 : Pass BKWLatinSevenTree.table 2156 36
    (partners ⟨70438540543008,426505549133888,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_62 : Pass BKWLatinSevenTree.table 2192 36
    (partners ⟨70437741528096,426507147163712,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_63 : Pass BKWLatinSevenTree.table 2228 36
    (partners ⟨70403650225184,426575329769536,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_7 : Pass BKWLatinSevenTree.table 1972 292 (pairs BKWLatinSevenData3.terms7 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_56 (pass_cons witness_57 (pass_cons witness_58 (pass_cons witness_59 (pass_cons witness_60 (pass_cons witness_61 (pass_cons witness_62 (pass_cons witness_63 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast3
