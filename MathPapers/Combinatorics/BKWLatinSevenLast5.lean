import MathPapers.Combinatorics.BKWLatinSevenLast4

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast5

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_80 : Pass BKWLatinSevenTree.table 2841 36
    (partners ⟨70644168392864,426094293434176,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_81 : Pass BKWLatinSevenTree.table 2877 36
    (partners ⟨70644167368736,426094295482432,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_82 : Pass BKWLatinSevenTree.table 2913 36
    (partners ⟨70439620575392,426503389069120,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_83 : Pass BKWLatinSevenTree.table 2949 34
    (partners ⟨70439619551264,426503391117376,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_84 : Pass BKWLatinSevenTree.table 2983 36
    (partners ⟨9348005757088,548686618705728,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_85 : Pass BKWLatinSevenTree.table 3019 35
    (partners ⟨9348004732960,548686620753984,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_86 : Pass BKWLatinSevenTree.table 3054 38
    (partners ⟨70508464865440,426365700489024,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_87 : Pass BKWLatinSevenTree.table 3092 38
    (partners ⟨70508335857824,426365958504256,true⟩ BKWLatinSevenData4.rows) := by decide

theorem group_10 : Pass BKWLatinSevenTree.table 2841 289 (pairs BKWLatinSevenData3.terms10 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_80 (pass_cons witness_81 (pass_cons witness_82 (pass_cons witness_83 (pass_cons witness_84 (pass_cons witness_85 (pass_cons witness_86 (pass_cons witness_87 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_88 : Pass BKWLatinSevenTree.table 3130 36
    (partners ⟨70508334833696,426365960552512,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_89 : Pass BKWLatinSevenTree.table 3166 36
    (partners ⟨70508332752928,426365964714048,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_90 : Pass BKWLatinSevenTree.table 3202 39
    (partners ⟨18144223592608,531094183034688,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_91 : Pass BKWLatinSevenTree.table 3241 37
    (partners ⟨18144094584992,531094441049920,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_92 : Pass BKWLatinSevenTree.table 3278 36
    (partners ⟨18144093560864,531094443098176,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_93 : Pass BKWLatinSevenTree.table 3314 36
    (partners ⟨18144091480096,531094447259712,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_94 : Pass BKWLatinSevenTree.table 3350 34
    (partners ⟨35751316193440,495879997833024,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_95 : Pass BKWLatinSevenTree.table 3384 35
    (partners ⟨35735335895200,495911958429504,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_11 : Pass BKWLatinSevenTree.table 3130 289 (pairs BKWLatinSevenData3.terms11 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_88 (pass_cons witness_89 (pass_cons witness_90 (pass_cons witness_91 (pass_cons witness_92 (pass_cons witness_93 (pass_cons witness_94 (pass_cons witness_95 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast5
