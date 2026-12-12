import MathPapers.Combinatorics.BKWLatinSevenLast1

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast2

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_32 : Pass BKWLatinSevenTree.table 1117 33
    (partners ⟨8832609683488,549717410852928,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_33 : Pass BKWLatinSevenTree.table 1150 35
    (partners ⟨17884248277152,531614133665600,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_34 : Pass BKWLatinSevenTree.table 1185 36
    (partners ⟨17884248033312,531614134153280,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_35 : Pass BKWLatinSevenTree.table 1221 36
    (partners ⟨17884245952544,531614138314816,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_36 : Pass BKWLatinSevenTree.table 1257 36
    (partners ⟨17867466639392,531647696941120,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_37 : Pass BKWLatinSevenTree.table 1293 35
    (partners ⟨17628827519008,532124975181888,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_38 : Pass BKWLatinSevenTree.table 1328 35
    (partners ⟨17867735302304,531647159615296,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_39 : Pass BKWLatinSevenTree.table 1363 37
    (partners ⟨17867735058464,531647160102976,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_4 : Pass BKWLatinSevenTree.table 1117 283 (pairs BKWLatinSevenData3.terms4 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_32 (pass_cons witness_33 (pass_cons witness_34 (pass_cons witness_35 (pass_cons witness_36 (pass_cons witness_37 (pass_cons witness_38 (pass_cons witness_39 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_40 : Pass BKWLatinSevenTree.table 1400 36
    (partners ⟨17867603970080,531647422279744,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_41 : Pass BKWLatinSevenTree.table 1436 35
    (partners ⟨17867337631776,531647954956352,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_42 : Pass BKWLatinSevenTree.table 1471 35
    (partners ⟨17628698511392,532125233197120,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_43 : Pass BKWLatinSevenTree.table 1506 36
    (partners ⟨17663187484832,532056255250240,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_44 : Pass BKWLatinSevenTree.table 1542 36
    (partners ⟨17663187240992,532056255737920,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_45 : Pass BKWLatinSevenTree.table 1578 36
    (partners ⟨17663056152608,532056517914688,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_46 : Pass BKWLatinSevenTree.table 1614 36
    (partners ⟨8935813939360,549511002341184,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_47 : Pass BKWLatinSevenTree.table 1650 36
    (partners ⟨8935813695520,549511002828864,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_5 : Pass BKWLatinSevenTree.table 1400 286 (pairs BKWLatinSevenData3.terms5 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_40 (pass_cons witness_41 (pass_cons witness_42 (pass_cons witness_43 (pass_cons witness_44 (pass_cons witness_45 (pass_cons witness_46 (pass_cons witness_47 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast2
