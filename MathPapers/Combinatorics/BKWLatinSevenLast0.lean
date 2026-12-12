import MathPapers.Combinatorics.BKWLatinSevenTree
import MathPapers.Combinatorics.BKWLatinSevenChunks

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast0

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_0 : Pass BKWLatinSevenTree.table 0 32
    (partners ⟨8847641281568,549687347656768,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_1 : Pass BKWLatinSevenTree.table 32 33
    (partners ⟨17643730109472,532095170000960,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_2 : Pass BKWLatinSevenTree.table 65 34
    (partners ⟨17678087750688,532026454718528,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_3 : Pass BKWLatinSevenTree.table 99 36
    (partners ⟨17661308437536,532060013344832,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_4 : Pass BKWLatinSevenTree.table 135 35
    (partners ⟨17627217134624,532128195950656,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_5 : Pass BKWLatinSevenTree.table 170 35
    (partners ⟨8950714205216,549481201809472,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_6 : Pass BKWLatinSevenTree.table 205 36
    (partners ⟨8933934892064,549514760435776,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_7 : Pass BKWLatinSevenTree.table 241 33
    (partners ⟨8831660983328,549719308253248,true⟩ BKWLatinSevenData4.rows) := by decide

theorem group_0 : Pass BKWLatinSevenTree.table 0 274 (pairs BKWLatinSevenData3.terms0 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_0 (pass_cons witness_1 (pass_cons witness_2 (pass_cons witness_3 (pass_cons witness_4 (pass_cons witness_5 (pass_cons witness_6 (pass_cons witness_7 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_8 : Pass BKWLatinSevenTree.table 274 33
    (partners ⟨35235920119840,496910789980224,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_9 : Pass BKWLatinSevenTree.table 307 34
    (partners ⟨35270280085664,496842070048576,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_10 : Pass BKWLatinSevenTree.table 341 35
    (partners ⟨35270279841824,496842070536256,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_11 : Pass BKWLatinSevenTree.table 376 34
    (partners ⟨9088159449248,549206311321408,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_12 : Pass BKWLatinSevenTree.table 410 35
    (partners ⟨9088159205408,549206311809088,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_13 : Pass BKWLatinSevenTree.table 445 36
    (partners ⟨35338995368096,496704639483712,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_14 : Pass BKWLatinSevenTree.table 481 36
    (partners ⟨35338995124256,496704639971392,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_15 : Pass BKWLatinSevenTree.table 517 36
    (partners ⟨35338993043488,496704644132928,true⟩ BKWLatinSevenData4.rows) := by decide

theorem group_1 : Pass BKWLatinSevenTree.table 274 279 (pairs BKWLatinSevenData3.terms1 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_8 (pass_cons witness_9 (pass_cons witness_10 (pass_cons witness_11 (pass_cons witness_12 (pass_cons witness_13 (pass_cons witness_14 (pass_cons witness_15 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast0
