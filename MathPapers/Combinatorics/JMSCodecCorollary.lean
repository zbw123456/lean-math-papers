import MathPapers.Combinatorics.JMSCodecWork

/-! The measured solver on arbitrary decidable colour types.
Only the linear term in the upper bound depends on the raw list length. -/
namespace MathPapers.Combinatorics.JMSCodecCorollary
open BKWCut BKWMachine BKWVariableLists JMSCodecPalette JMSCodecRestore JMSCodecAPI
  JMSCodecWork JMSBoundSpokes
variable {n m h : ℕ} {C : Type*} [DecidableEq C]

def cap (a s : ℕ) := preCap a s + 1000000000*(6*a+2)^22

variable (G : Multi n m) (host : Fin h → Fin n) (V : Input n C) (E : Input m C) (H : Input h C)

def inner :=
  let S := palette V E H
  JMSTimeCorollary.execute G host (number S 5 V) (number S 5 E) (number S 4 H)

theorem agrees : (inner G host V E H).value = underlying G host V E H :=
  JMSTimeCorollary.agrees ..

theorem inner_bound : (inner G host V E H).clock () ≤ 1000000000*(6*(n+m+h)+2)^22 := by
  let S := palette V E H
  exact (JMSTimeCorollary.time_bound G host (number S 5 V) (number S 5 E) (number S 4 H)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (budget V E H)) _))

def execute : Work (cap (n+m+h) (raw V E H)) (Option (Output C n m h)) :=
  ⟨run G host V E H,fun _ => prepare V E H + (inner G host V E H).clock (),
    Nat.add_le_add (pre_bound V E H) (inner_bound G host V E H)⟩

theorem mixed (ok : Allowed G host V E H) :
    (execute G host V E H).clock () ≤ cap (n+m+h) (raw V E H) ∧
    ∃ w, (execute G host V E H).value = some w ∧ Legal G host V E H w :=
  ⟨(execute G host V E H).bounded,success G host V E H ok⟩

theorem corollary_3_1 (deg : Subcubic G host)
    (hv : ∀ i, 5 ≤ (V.get i).toFinset.card) (he : ∀ i, 5 ≤ (E.get i).toFinset.card)
    (hh : ∀ i, 5 ≤ (H.get i).toFinset.card) :
    (execute G host V E H).clock () ≤ cap (n+m+h) (raw V E H) ∧
    ∃ w, (execute G host V E H).value = some w ∧ Legal G host V E H w :=
  mixed G host V E H ⟨deg,hv,he,fun i => (by decide : 4 ≤ 5).trans (hh i)⟩

end MathPapers.Combinatorics.JMSCodecCorollary
