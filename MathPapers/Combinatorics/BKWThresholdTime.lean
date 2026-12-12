import MathPapers.Combinatorics.BKWThresholdApplications
import MathPapers.Combinatorics.BKWCoreTime

/-! Scan accounting for the mixed kernel, reusing the two-core reinsertion cost. -/
namespace MathPapers.Combinatorics.BKWThresholdTime
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWSevenPaint BKWMachine BKWVertexClock
open BKWSixClock (phase)
open BKWCoreSets BKWCoreInduced BKWThresholdPeel BKWThresholdKernel BKWThresholdRestore
open BKWCoreFill (addLeaf)
open BKWCoreTime (findCap restoreCap afterCap addCap addM result)
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def findM (G : Multi n m) (r s : ℕ) (q : ℕ) : (k : ℕ) → (S : Nodes n) → Meter (findCap q k) (reduce G r s k S)
  | 0,S => up (charge 1 S) (by simp [findCap])
  | k+1,S => by
    let cont (o : Option (Fin n)) : Meter (phase q + findCap q k + 1) (match o with
        | none => S | some a => reduce G r s k (S.erase a)) := by
      cases o with
      | none => exact up (charge 1 S) (by omega)
      | some a => exact bindM (BKWSixClock.scan q (S.erase a)) (findM G r s q k)
    exact up (bindM (BKWSixClock.scan q (pick G r s S)) cont) (by simp only [findCap,Nat.succ_mul]; omega)

def restoreM (G : Multi n m) (r s : ℕ) (L : Item n m → List C) (w : Table n m C) (q : ℕ) :
    (k : ℕ) → (S : Nodes n) → Meter (restoreCap m q k) (restoreOn G r s L w k S)
  | 0,_ => up (charge 1 w) (by simp [restoreCap])
  | k+1,S => by
    let cont (o : Option (Fin n)) : Meter (phase q + (restoreCap m q k + addCap m q + 1) + 1) (match o with
        | none => w | some x => addLeaf G L S x (restoreOn G r s L w k (S.erase x))) := by
      cases o with
      | none => exact up (charge 1 w) (by omega)
      | some x =>
        exact bindM (BKWSixClock.scan q (S.erase x)) fun T =>
          bindM (restoreM G r s L w q k T) fun t => addM G L S x t q
    exact up (bindM (BKWSixClock.scan q (pick G r s S)) cont) (by simp only [restoreCap,Nat.succ_mul]; omega)

def afterM (G : Multi n m) (r s : ℕ) (V : Input n C) (E : Input m C) (S : Nodes n) (v c) (q : ℕ) :
    Meter (afterCap n m q) (result (restoreOn G r s (lists V E) (seed G S v c) n univ)) :=
  bindM (BKWSixClock.scan q (seed G S v c)) fun w =>
    bindM (restoreM G r s (lists V E) w q n univ) fun t => BKWSixClock.scan q (result t)

end MathPapers.Combinatorics.BKWThresholdTime
