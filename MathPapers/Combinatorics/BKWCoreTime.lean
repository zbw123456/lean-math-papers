import MathPapers.Combinatorics.BKWCoreCircuits
import MathPapers.Combinatorics.BKWSixClock

/-! Scan accounting for leaf search, edge-by-edge reinsertion, and the 2-core reduction. -/
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWCoreTime
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWSevenPaint BKWMachine BKWVertexClock
open BKWSixClock (phase)
open BKWForestRank BKWCoreSets BKWCoreLeaf BKWCoreFill BKWCoreInduced BKWCoreTransfer
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def findCap (q k : ℕ) := (k+1)*(2*phase q+5)

def findM (G : Multi n m) (q : ℕ) : (k : ℕ) → (S : Nodes n) → Meter (findCap q k) (coreOn G k S)
  | 0,S => up (charge 1 S) (by simp [findCap])
  | k+1,S => by
    let cont (o : Option (Fin n)) : Meter (phase q + findCap q k + 1) (match o with
        | none => S | some a => coreOn G k (S.erase a)) := by
      cases o with
      | none => exact up (charge 1 S) (by omega)
      | some a => exact bindM (BKWSixClock.scan q (S.erase a)) (findM G q k)
    exact up (bindM (BKWSixClock.scan q (leaf? G S)) cont) (by simp only [findCap,Nat.succ_mul]; omega)

def rowsCap (q k : ℕ) := (k+1)*(3*phase q+8)

def rowsM (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x : Fin n) (w : Table n m C) (q : ℕ) :
    (k : ℕ) → Meter (rowsCap q k) (scan G L S x w k)
  | 0 => up (charge 1 w) (by simp [rowsCap])
  | k+1 => by
    let cont (t : Table n m C) : Meter (3*phase q+3) (if h : k < m then
        if addRow G S x ⟨k,h⟩ then fill G L (stage G S x k) (.inr ⟨k,h⟩) t else t else t) := by
      split
      · rename_i h
        let e : Fin m := ⟨k,h⟩
        let choose (b : Bool) : Meter (2*phase q+1) (if b then fill G L (stage G S x k) (.inr e) t else t) := by
          cases b with
          | false => exact up (charge 1 t) (by omega)
          | true => exact up (bindM (BKWSixClock.scan q (stage G S x k)) (fun A => BKWSixClock.scan q (fill G L A (.inr e) t))) (by omega)
        exact retag (up (bindM (BKWSixClock.scan q (decide (addRow G S x e))) choose) (by omega)) (by simp [e])
      · exact up (charge 1 t) (by omega)
    exact up (bindM (rowsM G L S x w q k) cont) (by simp only [rowsCap,Nat.succ_mul]; omega)

def addCap (m q : ℕ) := rowsCap q m + (2*phase q+1) + 1

def addM (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x) (w : Table n m C) (q : ℕ) :
    Meter (addCap m q) (addLeaf G L S x w) :=
  up (bindM (rowsM G L S x w q m) (fun t => bindM (BKWSixClock.scan q (stage G S x m)) (fun A =>
    BKWSixClock.scan q (fill G L A (.inl x) t)))) (by unfold addCap; omega)

def restoreCap (m q k : ℕ) := (k+1)*(2*phase q + addCap m q+7)

def restoreM (G : Multi n m) (L : Item n m → List C) (w : Table n m C) (q : ℕ) :
    (k : ℕ) → (S : Nodes n) → Meter (restoreCap m q k) (restoreOn G L w k S)
  | 0,_ => up (charge 1 w) (by simp [restoreCap])
  | k+1,S => by
    let cont (o : Option (Fin n)) : Meter (phase q + (restoreCap m q k + addCap m q + 1) + 1) (match o with
        | none => w | some x => addLeaf G L S x (restoreOn G L w k (S.erase x))) := by
      cases o with
      | none => exact up (charge 1 w) (by omega)
      | some x =>
        exact bindM (BKWSixClock.scan q (S.erase x)) fun T =>
          bindM (restoreM G L w q k T) fun t => addM G L S x t q
    exact up (bindM (BKWSixClock.scan q (leaf? G S)) cont) (by simp only [restoreCap,Nat.succ_mul]; omega)

def size (V : Input n C) (E : Input m C) := n+m+entryCount V+entryCount E+1

def result (w : Table n m C) : Option (Vector C n × Vector C m) := do
  let a ← decode w.1
  let b ← decode w.2
  pure (a,b)

def afterCap (n m q : ℕ) := phase q + (restoreCap m q n + phase q + 1) + 1

def afterM (G : Multi n m) (V : Input n C) (E : Input m C) (S : Nodes n) (v c) (q : ℕ) :
    Meter (afterCap n m q) (result (restoreOn G (lists V E) (seed G S v c) n univ)) :=
  bindM (BKWSixClock.scan q (seed G S v c)) fun w =>
    bindM (restoreM G (lists V E) w q n univ) fun t => BKWSixClock.scan q (result t)

theorem overhead (n m q : ℕ) (hn : n ≤ q) (hm : m ≤ q) :
    findCap q n + afterCap n m q + 1 ≤ 2000000*(q+1)^10 := by
  calc _ ≤ findCap q q + afterCap q q q + 1 := by unfold findCap afterCap restoreCap addCap rowsCap; gcongr
       _ ≤ _ := by unfold findCap afterCap restoreCap addCap rowsCap phase; ring_nf; omega

end MathPapers.Combinatorics.BKWCoreTime
