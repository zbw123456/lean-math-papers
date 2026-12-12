import MathPapers.Combinatorics.BKWLatinSevenEarly7

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenFirstTable

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def entries : List Early := BKWLatinSevenEarly0.entriesGroup0 ++ BKWLatinSevenEarly0.entriesGroup1 ++ BKWLatinSevenEarly1.entriesGroup2 ++ BKWLatinSevenEarly1.entriesGroup3 ++ BKWLatinSevenEarly2.entriesGroup4 ++ BKWLatinSevenEarly2.entriesGroup5 ++ BKWLatinSevenEarly3.entriesGroup6 ++ BKWLatinSevenEarly3.entriesGroup7 ++ BKWLatinSevenEarly4.entriesGroup8 ++ BKWLatinSevenEarly4.entriesGroup9 ++ BKWLatinSevenEarly5.entriesGroup10 ++ BKWLatinSevenEarly5.entriesGroup11 ++ BKWLatinSevenEarly6.entriesGroup12 ++ BKWLatinSevenEarly6.entriesGroup13 ++ BKWLatinSevenEarly7.entriesGroup14

theorem checked : firstPairs.map compress = entries := by
  rw [firstPairs,BKWLatinSevenData0.checked,BKWLatinSevenData1.checked]
  simp only [BKWLatinSevenData0.rows,entries,early_append,BKWLatinSevenEarly0.group_0,BKWLatinSevenEarly0.group_1,BKWLatinSevenEarly1.group_2,BKWLatinSevenEarly1.group_3,BKWLatinSevenEarly2.group_4,BKWLatinSevenEarly2.group_5,BKWLatinSevenEarly3.group_6,BKWLatinSevenEarly3.group_7,BKWLatinSevenEarly4.group_8,BKWLatinSevenEarly4.group_9,BKWLatinSevenEarly5.group_10,BKWLatinSevenEarly5.group_11,BKWLatinSevenEarly6.group_12,BKWLatinSevenEarly6.group_13,BKWLatinSevenEarly7.group_14]

theorem total_glue {α : Type} {a b : List α} {f : α → Tally} {x y : Tally}
    (ha : total a f = x) (hb : total b f = y) : total (a++b) f = x+y := by
  calc total (a++b) f = total a f + total b f := by simp [total]
       _ = _ := congrArg₂ (·+·) ha hb

theorem total_step {α : Type} {a : α} {xs : List α} {f : α → Tally} {x y : Tally}
    (ha : f a = x) (hb : total xs f = y) : total (a::xs) f = x+y := by
  calc total (a::xs) f = f a + total xs f := by simp [total]
       _ = _ := congrArg₂ (·+·) ha hb

theorem total_done {α : Type} (f : α → Tally) : total [] f = 0 := rfl

theorem certify_row {m : Term} {c : Tally}
    (h : total entries (score BKWLatinSevenTree.table m) = c) : chunk m = c :=
  (BKWLatinSevenLastTable.certified m).trans ((congrArg (fun xs => total xs (score BKWLatinSevenTree.table m)) checked).trans h)

theorem combine_entries {f : Early → Tally} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : Tally}
    (h0 : total BKWLatinSevenEarly0.entriesGroup0 f = v0)
    (h1 : total BKWLatinSevenEarly0.entriesGroup1 f = v1)
    (h2 : total BKWLatinSevenEarly1.entriesGroup2 f = v2)
    (h3 : total BKWLatinSevenEarly1.entriesGroup3 f = v3)
    (h4 : total BKWLatinSevenEarly2.entriesGroup4 f = v4)
    (h5 : total BKWLatinSevenEarly2.entriesGroup5 f = v5)
    (h6 : total BKWLatinSevenEarly3.entriesGroup6 f = v6)
    (h7 : total BKWLatinSevenEarly3.entriesGroup7 f = v7)
    (h8 : total BKWLatinSevenEarly4.entriesGroup8 f = v8)
    (h9 : total BKWLatinSevenEarly4.entriesGroup9 f = v9)
    (h10 : total BKWLatinSevenEarly5.entriesGroup10 f = v10)
    (h11 : total BKWLatinSevenEarly5.entriesGroup11 f = v11)
    (h12 : total BKWLatinSevenEarly6.entriesGroup12 f = v12)
    (h13 : total BKWLatinSevenEarly6.entriesGroup13 f = v13)
    (h14 : total BKWLatinSevenEarly7.entriesGroup14 f = v14)
    : total entries f = v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 := by
  simp only [entries, show ∀ a b, total (a++b) f = total a f + total b f from fun a b => by simp [total],
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

end MathPapers.Combinatorics.BKWLatinSevenFirstTable
