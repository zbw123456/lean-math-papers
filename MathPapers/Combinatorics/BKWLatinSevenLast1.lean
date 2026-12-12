import MathPapers.Combinatorics.BKWLatinSevenLast0

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLast1

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem witness_16 : Pass BKWLatinSevenTree.table 553 36
    (partners ⟨35322213730336,496738202759232,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_17 : Pass BKWLatinSevenTree.table 589 35
    (partners ⟨35219939821600,496942750576704,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_18 : Pass BKWLatinSevenTree.table 624 36
    (partners ⟨35322482393248,496737665433408,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_19 : Pass BKWLatinSevenTree.table 660 36
    (partners ⟨35322482149408,496737665921088,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_20 : Pass BKWLatinSevenTree.table 696 35
    (partners ⟨35322351061024,496737928097856,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_21 : Pass BKWLatinSevenTree.table 731 35
    (partners ⟨35322084722720,496738460774464,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_22 : Pass BKWLatinSevenTree.table 766 35
    (partners ⟨35219810813984,496943008591936,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_23 : Pass BKWLatinSevenTree.table 801 35
    (partners ⟨35254299787424,496874030645056,true⟩ BKWLatinSevenData4.rows) := by decide

theorem group_2 : Pass BKWLatinSevenTree.table 553 283 (pairs BKWLatinSevenData3.terms2 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_16 (pass_cons witness_17 (pass_cons witness_18 (pass_cons witness_19 (pass_cons witness_20 (pass_cons witness_21 (pass_cons witness_22 (pass_cons witness_23 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))

theorem witness_24 : Pass BKWLatinSevenTree.table 836 35
    (partners ⟨35254299543584,496874031132736,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_25 : Pass BKWLatinSevenTree.table 871 35
    (partners ⟨35254168455200,496874293309504,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_26 : Pass BKWLatinSevenTree.table 906 35
    (partners ⟨35253369440288,496875891339328,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_27 : Pass BKWLatinSevenTree.table 941 35
    (partners ⟨35219278137376,496944073945152,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_28 : Pass BKWLatinSevenTree.table 976 34
    (partners ⟨9072179151008,549238271917888,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_29 : Pass BKWLatinSevenTree.table 1010 36
    (partners ⟨9072178907168,549238272405568,true⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_30 : Pass BKWLatinSevenTree.table 1046 36
    (partners ⟨9072047818784,549238534582336,false⟩ BKWLatinSevenData4.rows) := by decide

theorem witness_31 : Pass BKWLatinSevenTree.table 1082 35
    (partners ⟨9071248803872,549240132612160,true⟩ BKWLatinSevenData4.rows) := by decide

theorem group_3 : Pass BKWLatinSevenTree.table 836 281 (pairs BKWLatinSevenData3.terms3 BKWLatinSevenData4.rows) := by
  exact pass_cons witness_24 (pass_cons witness_25 (pass_cons witness_26 (pass_cons witness_27 (pass_cons witness_28 (pass_cons witness_29 (pass_cons witness_30 (pass_cons witness_31 (show Pass _ _ 0 (pairs [] BKWLatinSevenData4.rows) from pass_nil _ _))))))))


end MathPapers.Combinatorics.BKWLatinSevenLast1
