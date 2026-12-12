import MathPapers.Combinatorics.JMSRunRecursion

/-! Unguarded input interface: failure signals that the sufficient hypotheses were not met. -/
namespace MathPapers.Combinatorics.JMSRunAPI
open BKWCut BKWVariableLists BKWTotalColoring BKWShannon JMSRunTable JMSRunRecursion
variable {n m : ℕ}

local instance (V : Input n ℕ) : Decidable (Wide V) := by unfold Wide; infer_instance

def run (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) :
    Option (Vector ℕ n × Vector ℕ m) :=
  if h : Wide V ∧ Wide E ∧ maxDegree G ≤ 3 then some (color G V E h.1 h.2.1 h.2.2).val
  else none

theorem success (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) : ∃ w, run G V E = some w ∧ totalLegal G V E w := by
  exact ⟨_,by rw [run,dif_pos (show Wide V ∧ Wide E ∧ maxDegree G ≤ 3 from ⟨hv,he,cap⟩)],
    JMSRunRecursion.correct G V E hv he cap⟩

theorem correct (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) {w}
    (found : run G V E = some w) : totalLegal G V E w := by
  unfold run at found
  split at found
  next ok =>
    obtain rfl := Option.some.inj found
    exact JMSRunRecursion.correct G V E ok.1 ok.2.1 ok.2.2
  next => contradiction

theorem failure (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) :
    run G V E = none ↔ ¬ (Wide V ∧ Wide E ∧ maxDegree G ≤ 3) := by
  unfold run
  split <;> simp_all

end MathPapers.Combinatorics.JMSRunAPI
