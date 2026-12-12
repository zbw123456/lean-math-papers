import MathPapers.Combinatorics.BKWLatinSevenLast6

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast7

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_112 : Pass BKWLatinSevenTree.table 3974 34
    (partners ⟨17867336851488,531647956516928,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_113 : Pass BKWLatinSevenTree.table 4008 34
    (partners ⟨17628697731104,532125234757696,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_114 : Pass BKWLatinSevenTree.table 4042 34
    (partners ⟨17663055372320,532056519475264,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_115 : Pass BKWLatinSevenTree.table 4076 34
    (partners ⟨8935681826848,549511266566208,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_14 : Pass BKWLatinSevenTree.table 3974 136 (pairs BKWLatinSevenData3.terms14 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_112 (pass_cons witness_113 (pass_cons witness_114 (pass_cons witness_115 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))


end MathPapers.Combinatorics.BKWLatinSevenLast7
