import MathPapers.Combinatorics.JMSHalfGreedy
import MathPapers.Combinatorics.JMSRunAPI

/-! A complete executable solver for natural-number labels, including halfedges. -/
namespace MathPapers.Combinatorics.JMSHalfAPI
open BKWCut BKWVariableLists BKWTotalColoring JMSBoundSpokes JMSHalfAvailable JMSRunTable
variable {n m h : ℕ}

abbrev Output (n m h : ℕ) := Vector ℕ n × Vector ℕ m × Vector ℕ h

variable (G : Multi n m) (host : Fin h → Fin n) (V : Input n ℕ) (E : Input m ℕ) (H : Input h ℕ)

def Legal (w : Output n m h) :=
  totalLegal G V E (w.1,w.2.1) ∧ Fit G host (fun i => (H.get i).toFinset)
    w.1.get w.2.1.get w.2.2.get

def Admissible := Subcubic G host ∧ Wide V ∧ Wide E ∧ Enough H

instance : Decidable (Admissible G host V E H) := by
  unfold Admissible Subcubic Wide Enough
  infer_instance

def run : Option (Output n m h) :=
  if Admissible G host V E H then
    (JMSRunAPI.run G V E).map fun w => (w.1,w.2,JMSHalfGreedy.run G host H w.1 w.2 h)
  else none

theorem success (ok : Admissible G host V E H) :
    ∃ w, run G host V E H = some w ∧ Legal G host V E H w := by
  obtain ⟨cap,hv,he,hh⟩ := ok
  obtain ⟨⟨v,c⟩,eq,valid⟩ := JMSRunAPI.success G V E hv he (JMSBoundTheorem.ordinary_cap G host cap)
  refine ⟨(v,c,JMSHalfGreedy.run G host H v c h),?_,valid,JMSHalfGreedy.correct G host H v c cap hh⟩
  rw [run,if_pos (show Admissible G host V E H from ⟨cap,hv,he,hh⟩),eq]
  rfl

theorem correct {w} (found : run G host V E H = some w) : Legal G host V E H w := by
  by_cases ok : Admissible G host V E H
  · obtain ⟨a,eq,good⟩ := success G host V E H ok
    exact Option.some.inj (eq.symm.trans found) ▸ good
  · simp [run,ok] at found

theorem failure : run G host V E H = none ↔ ¬ Admissible G host V E H := by
  constructor
  · intro no ok
    obtain ⟨w,eq,_⟩ := success G host V E H ok
    rw [no] at eq
    contradiction
  · intro no
    simp [run,no]

theorem five (cap : Subcubic G host) (hv : Wide V) (he : Wide E) (hh : Wide H) :
    ∃ w, run G host V E H = some w ∧ Legal G host V E H w :=
  success G host V E H ⟨cap,hv,he,fun i => (by decide : 4 ≤ 5).trans (hh i)⟩

end MathPapers.Combinatorics.JMSHalfAPI
