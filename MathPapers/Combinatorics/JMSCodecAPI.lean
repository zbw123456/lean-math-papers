import MathPapers.Combinatorics.JMSCodecRestore

/-! A five-list solver over any decidable colour type, with the mixed halfedge threshold. -/
namespace MathPapers.Combinatorics.JMSCodecAPI
open BKWCut BKWVariableLists JMSCodecPalette JMSCodecRestore JMSBoundSpokes
variable {n m h : ℕ} {C : Type*} [DecidableEq C]
variable (G : Multi n m) (host : Fin h → Fin n) (V : Input n C) (E : Input m C) (H : Input h C)

def Allowed := Subcubic G host ∧ (∀ i, 5 ≤ (V.get i).toFinset.card) ∧
  (∀ i, 5 ≤ (E.get i).toFinset.card) ∧ (∀ i, 4 ≤ (H.get i).toFinset.card)

def underlying :=
  let S := palette V E H
  JMSHalfAPI.run G host (number S 5 V) (number S 5 E) (number S 4 H)

theorem iff_allowed : JMSHalfAPI.Admissible G host (number (palette V E H) 5 V)
    (number (palette V E H) 5 E) (number (palette V E H) 4 H) ↔ Allowed G host V E H := by
  obtain ⟨vs,es,hs⟩ := parts V E H
  unfold JMSHalfAPI.Admissible JMSRunTable.Wide JMSHalfAvailable.Enough Allowed
  simp only [JMSCodecPalette.room _ 5 V vs,JMSCodecPalette.room _ 5 E es,JMSCodecPalette.room _ 4 H hs]

def run : Option (Output C n m h) :=
  let S := palette V E H
  let sub := parts V E H
  match eq : underlying G host V E H with
  | none => none
  | some w => some (JMSCodecRestore.decode G host V E H S sub.1 sub.2.1 sub.2.2 w
      (JMSHalfAPI.correct G host (number S 5 V) (number S 5 E) (number S 4 H) eq))

theorem failure : run G host V E H = none ↔ ¬ Allowed G host V E H := by
  have eq : underlying G host V E H = none ↔ ¬ Allowed G host V E H :=
    (JMSHalfAPI.failure ..).trans (not_congr (iff_allowed G host V E H))
  rw [←eq]
  unfold run
  split <;> simp_all

theorem correct {w} (found : run G host V E H = some w) : Legal G host V E H w := by
  unfold run at found
  split at found
  · contradiction
  · obtain rfl := Option.some.inj found
    exact JMSCodecRestore.correct ..

theorem success (ok : Allowed G host V E H) :
    ∃ w, run G host V E H = some w ∧ Legal G host V E H w := by
  cases eq : run G host V E H with
  | none => exact ((failure G host V E H).mp eq ok).elim
  | some w => exact ⟨w,rfl,correct G host V E H eq⟩

end MathPapers.Combinatorics.JMSCodecAPI
