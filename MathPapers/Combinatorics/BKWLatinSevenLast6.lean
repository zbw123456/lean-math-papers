import MathPapers.Combinatorics.BKWLatinSevenLast5

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast6

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_96 : Pass BKWLatinSevenTree.table 3419 36
    (partners ⟨35735206887584,495912216444736,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_97 : Pass BKWLatinSevenTree.table 3455 36
    (partners ⟨35735205863456,495912218492992,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_98 : Pass BKWLatinSevenTree.table 3491 36
    (partners ⟨35735203782688,495912222654528,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_99 : Pass BKWLatinSevenTree.table 3527 36
    (partners ⟨35734404767776,495913820684352,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_100 : Pass BKWLatinSevenTree.table 3563 35
    (partners ⟨35734674210976,495913281797952,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_101 : Pass BKWLatinSevenTree.table 3598 36
    (partners ⟨35734673186848,495913283846208,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_102 : Pass BKWLatinSevenTree.table 3634 35
    (partners ⟨35322350280736,496737929658432,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_103 : Pass BKWLatinSevenTree.table 3669 34
    (partners ⟨35322083942432,496738462335040,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_12 : Pass BKWLatinSevenTree.table 3419 284 (pairs BKWLatinSevenData3.terms12 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_96 (pass_cons witness_97 (pass_cons witness_98 (pass_cons witness_99 (pass_cons witness_100 (pass_cons witness_101 (pass_cons witness_102 (pass_cons witness_103 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_104 : Pass BKWLatinSevenTree.table 3703 34
    (partners ⟨35219810033696,496943010152512,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_105 : Pass BKWLatinSevenTree.table 3737 35
    (partners ⟨35254167674912,496874294870080,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_106 : Pass BKWLatinSevenTree.table 3772 34
    (partners ⟨35253368660000,496875892899904,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_107 : Pass BKWLatinSevenTree.table 3806 34
    (partners ⟨35219277357088,496944075505728,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_108 : Pass BKWLatinSevenTree.table 3840 34
    (partners ⟨9072047038496,549238536142912,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_109 : Pass BKWLatinSevenTree.table 3874 34
    (partners ⟨9071248023584,549240134172736,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_110 : Pass BKWLatinSevenTree.table 3908 32
    (partners ⟨8832608903200,549717412413504,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_111 : Pass BKWLatinSevenTree.table 3940 34
    (partners ⟨17867603189792,531647423840320,false⟩ BKWLatinSevenData4.rows) := by decide

theorem group_13 : Pass BKWLatinSevenTree.table 3703 271 (pairs BKWLatinSevenData3.terms13 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_104 (pass_cons witness_105 (pass_cons witness_106 (pass_cons witness_107 (pass_cons witness_108 (pass_cons witness_109 (pass_cons witness_110 (pass_cons witness_111 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast6
