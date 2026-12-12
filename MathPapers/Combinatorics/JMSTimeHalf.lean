import MathPapers.Combinatorics.JMSTimeRecursion

/-! Halfedge greedy loop, input guard and output assembly. -/
namespace MathPapers.Combinatorics.JMSTimeHalf
open Finset BKWCut BKWVariableLists BKWMachine BKWVertexClock BKWSixClock
  JMSTimeBudget JMSTimeLocal JMSTimeRecursion JMSHalfAPI
variable {n m h q : ℕ}

def halfCap (q t : ℕ) := (t+1)*(phase q+1)

def halfM (G : Multi n m) (host : Fin h → Fin n) (H : Input h ℕ)
    (v : Vector ℕ n) (c : Vector ℕ m) (q : ℕ) :
    (t : ℕ) → Meter (halfCap q t) (JMSHalfGreedy.run G host H v c t)
  | 0 => up (charge (phase q) _) (by simp [halfCap])
  | t+1 => by
    let choose (a : Vector ℕ h) : Meter (phase q)
        (if lt : t < h then JMSHalfGreedy.step G host H v c a ⟨t,lt⟩ else a) :=
      charge _ _
    rw [JMSHalfGreedy.run]
    exact up (bindM (halfM G host H v c q t) choose) (by unfold halfCap; rw [Nat.succ_mul (t+1)]; omega)

def finishM (G : Multi n m) (host : Fin h → Fin n) (H : Input h ℕ) (q : ℕ)
    (w : Option (Vector ℕ n × Vector ℕ m)) :
    Meter (halfCap q h + 2)
      (w.map fun x => (x.1,x.2,JMSHalfGreedy.run G host H x.1 x.2 h)) := by
  cases w with
  | none => exact up (charge 1 none) (by omega)
  | some x =>
    exact bindM (halfM G host H x.1 x.2 q h) (fun a => charge 1 (some (x.1,x.2,a)))

def totalCap (q : ℕ) := phase q + (fuel q q + phase q + (halfCap q q + 2) + 1)

def checked {α : Type} {v : α} {k : ℕ} (q : ℕ) (sub : Meter k v)
    (bound : k ≤ fuel q q + phase q + (halfCap q q + 2) + 1) : Meter (totalCap q) v :=
  ⟨⟨sub.value,fun _ => phase q + sub.clock (),
    Nat.add_le_add_left (sub.bounded.trans bound) _⟩,sub.agrees⟩

attribute [local irreducible] JMSRunAPI.run JMSHalfGreedy.run
set_option maxHeartbeats 500000 in
def measured (G : Multi n m) (host : Fin h → Fin n) (V : Input n ℕ) (E : Input m ℕ)
    (H : Input h ℕ) : Meter (totalCap (input V E H)) (JMSHalfAPI.run G host V E H) := by
  let q := input V E H
  obtain ⟨small,le,_,budget⟩ := initial V E H
  unfold JMSHalfAPI.run
  split
  next =>
    let sub := bindM (runM G V E small) (finishM G host H q)
    have main : fuel q (n+m+1) ≤ fuel q q := Nat.mul_le_mul_right _ (Nat.succ_le_succ budget)
    have halves : halfCap q h ≤ halfCap q q := Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
    exact checked q sub (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right main _) (Nat.add_le_add_right halves _)) _)
  next => exact up (charge (phase q) none) (Nat.le_add_right ..)

end MathPapers.Combinatorics.JMSTimeHalf
