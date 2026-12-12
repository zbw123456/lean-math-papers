import MathPapers.Combinatorics.JMSTimeHalf

/-! Juvan–Mohar–Škrekovski, Corollary 3.1, in the project's sequential scan model. -/
namespace MathPapers.Combinatorics.JMSTimeCorollary
open BKWCut BKWMachine BKWVariableLists JMSRunTable JMSBoundSpokes JMSHalfAPI
  JMSTimeHalf JMSTimeBudget JMSTimeLocal
variable {n m h : ℕ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem polynomial (q : ℕ) : totalCap q ≤ 1000000000*(q+1)^22 := by
  unfold totalCap fuel layer clusterCap halfCap JMSWalkWork.cap JMSWalkWork.trialCap
    JMSWalkWork.constructCost JMSWalkWork.width JMSDPWork.cap JMSDPWork.width
    JMSDPClock.bound BKWSixClock.phase
  ring_nf
  omega

variable (G : Multi n m) (host : Fin h → Fin n) (V : Input n ℕ) (E : Input m ℕ) (H : Input h ℕ)

def execute : Work (totalCap (input V E H)) (Option (Output n m h)) :=
  (measured G host V E H).toWork

theorem agrees : (execute G host V E H).value = JMSHalfAPI.run G host V E H :=
  (measured G host V E H).agrees

theorem time_bound : (execute G host V E H).clock () ≤ 1000000000*(input V E H+1)^22 :=
  (execute G host V E H).bounded.trans (polynomial _)

theorem mixed (ok : Admissible G host V E H) :
    (execute G host V E H).clock () ≤ 1000000000*(input V E H+1)^22 ∧
    ∃ w, (execute G host V E H).value = some w ∧ Legal G host V E H w := by
  rw [agrees]
  exact ⟨time_bound G host V E H,JMSHalfAPI.success G host V E H ok⟩

theorem corollary_3_1 (cap : Subcubic G host) (hv : Wide V) (he : Wide E) (hh : Wide H) :
    (execute G host V E H).clock () ≤ 1000000000*(input V E H+1)^22 ∧
    ∃ w, (execute G host V E H).value = some w ∧ Legal G host V E H w :=
  mixed G host V E H ⟨cap,hv,he,fun i => (by decide : 4 ≤ 5).trans (hh i)⟩

end MathPapers.Combinatorics.JMSTimeCorollary
