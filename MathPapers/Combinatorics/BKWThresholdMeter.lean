import MathPapers.Combinatorics.BKWThresholdAPI
import MathPapers.Combinatorics.JMSTimeCorollary

/-! Composition in the sequential scan model. -/
namespace MathPapers.Combinatorics.BKWThresholdMeter
open BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWCoreInduced BKWCoreSets
  BKWThresholdKernel BKWThresholdTime BKWThresholdAPI BKWMachine BKWVertexClock BKWNineRestriction
  JMSTimeBudget JMSTimeLocal
open BKWSixClock (phase)
open BKWCoreTime (afterCap findCap)
variable {n m q : ℕ}

def finishCap (n m q : ℕ) := phase q + (fuel q q + phase q + afterCap n m q + 1)

attribute [local irreducible] JMSRunAPI.run BKWThresholdRestore.restoreOn
def continuation (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ)
    (S : Nodes n) (w : Option (Vector ℕ (size S) × Vector ℕ (size (rows G S)))) :
    Option (Vector ℕ n × Vector ℕ m) := do
  let t ← w
  BKWCoreTime.result (BKWThresholdRestore.restoreOn G a b (BKWSevenPaint.lists V E)
    (seed G S t.1 t.2) n Finset.univ)

def contM (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ)
    (S : Nodes n) (w : Option (Vector ℕ (size S) × Vector ℕ (size (rows G S)))) :
    Meter (afterCap n m q) (continuation G a b V E S w) := by
  cases w with
  | none => exact up (charge 1 none) (by unfold afterCap; omega)
  | some t => exact afterM G a b V E S t.1 t.2 q

attribute [local irreducible] JMSTimeRecursion.runM contM

def prepare {α : Type} {v : α} {k : ℕ} (q : ℕ) (task : Meter k v) : Meter (phase q + k) v :=
  ⟨⟨task.value,fun _ => phase q + task.clock (),Nat.add_le_add_left task.bounded _⟩,task.agrees⟩

def finishM (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ)
    (small : Small q V E) (dim : n+m+1 ≤ q) (S : Nodes n) :
    Meter (finishCap n m q) (finish G a b V E S) := by
  let r := rows G S
  let sub := JMSTimeRecursion.runM (BKWCoreInduced.induced G S)
    (takeInput S V) (takeInput r E) (JMSTimeBudget.induced V E small S r)
  have cut : size S + size r + 1 ≤ q :=
    (Nat.add_le_add_right (Nat.add_le_add (size_le S) (size_le r)) 1).trans dim
  have cost : fuel q (size S + size r + 1) ≤ fuel q q := Nat.mul_le_mul_right _ (Nat.succ_le_succ cut)
  let task := bindM (f := continuation G a b V E S) sub (contM (q := q) G a b V E S)
  have h : fuel q (size S + size r + 1) + phase q + afterCap n m q + 1 ≤
      fuel q q + phase q + afterCap n m q + 1 := by omega
  exact prepare q (up task h)

def bound (n m q : ℕ) := phase q + (findCap q n + finishCap n m q + 1)

attribute [local irreducible] finish finishM findM
def measured (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ) :
    Meter (bound n m (input V E #v[])) (run G a b V E) := by
  let q := input V E #v[]
  obtain ⟨small,_,_,dim⟩ := initial V E #v[]
  unfold run
  split
  · let task := bindM (f := finish G a b V E) (findM G a b q n Finset.univ) (finishM G a b V E small dim)
    exact prepare q task
  · exact up (charge (phase q) none) (by unfold bound; exact Nat.le_add_right _ _)

theorem polynomial (dim : n+m+1 ≤ q) : bound n m q ≤ 1002000000*(q+1)^22 := by
  have a := BKWCoreTime.overhead n m q (by omega) (by omega)
  have b := JMSTimeCorollary.polynomial q
  have h : (q+1)^10 ≤ (q+1)^22 := Nat.pow_le_pow_right (by omega) (by decide)
  have : phase q ≤ JMSTimeHalf.halfCap q q := by unfold JMSTimeHalf.halfCap; rw [Nat.succ_mul]; omega
  unfold bound finishCap
  unfold JMSTimeHalf.totalCap at b
  omega

end MathPapers.Combinatorics.BKWThresholdMeter
