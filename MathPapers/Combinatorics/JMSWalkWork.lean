import MathPapers.Combinatorics.JMSWalkSearch
import MathPapers.Combinatorics.JMSDPClock

/-! Upper bounds for pair generation, cyclic probes and the increasing-length search. -/
namespace MathPapers.Combinatorics.JMSWalkWork
open JMSRingShortest JMSWalkWord JMSWalkSearch JMSDPClock BKWCut BKWMachine BKWCoreSets Finset
variable {n m : ℕ}

def width (n : ℕ) := n*n+1

def constructCost (n m : ℕ) := 1 + n*n*(m+1)

def trialCost (G : Multi n m) (t : ℕ) :=
  constructCost n m + solveCost (fun _ => pairs G) (fun _ => step) (t+2)

def ticks (G : Multi n m) : ℕ → ℕ
  | 0 => 1
  | t+1 => ticks G t + 1 + if (seek G t).isSome then 0 else trialCost G t

def trialCap (n m : ℕ) := constructCost n m + bound (width n) (n+2)
def cap (n m : ℕ) := 1 + n * (1 + trialCap n m)

theorem width_ok (G : Multi n m) : (pairs G).length ≤ width n := by
  apply (List.length_filter_le ..).trans
  rw [List.length_product,List.length_finRange]
  exact Nat.le_succ _

theorem trial_bound (G : Multi n m) {t} (le : t ≤ n) : trialCost G t ≤ trialCap n m := by
  apply Nat.add_le_add_left
  apply (time _ _ (w := width n) (by unfold width; omega) (fun _ => width_ok G) _).trans
  unfold bound
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 2)) _) _) _)) _

theorem time_bound (G : Multi n m) {t} (le : t ≤ n) :
    ticks G t ≤ 1 + t * (1 + trialCap n m) := by
  induction t with
  | zero => simp [ticks]
  | succ t ih =>
    rw [ticks,Nat.succ_mul]
    have := trial_bound G (t := t) (by omega)
    have := ih (by omega)
    split <;> omega

def execute (G : Multi n m) : Work (cap n m) (Option (Output n)) :=
  ⟨seek G n,fun _ => ticks G n,time_bound G le_rfl⟩

theorem verified (G : Multi n m) (non : 0 < n) (two : minTwo G univ) :
    (execute G).clock () ≤ cap n m ∧ ∃ w, (execute G).value = some w ∧ Shortest G w.2 :=
  ⟨time_bound G le_rfl,success G non two⟩

end MathPapers.Combinatorics.JMSWalkWork
