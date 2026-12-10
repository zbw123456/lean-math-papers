import MathPapers.Combinatorics.BKWForestColoring
import MathPapers.Combinatorics.BKWSixClock

/-! Polynomial cost in the project's finite-row scan model, with unit colour
comparisons. The executable creates rank and key vectors before traversing
the integer key range. The clock separately charges all leaf searches,
recursive calls, key lookups, singleton extensions and output decoding. -/
namespace MathPapers.Combinatorics.BKWForestTime

open Finset BKWCut BKWMachine BKWVariableLists BKWVertexGraph BKWVertexClock BKWSixClock
open BKWSevenPaint BKWForestRank BKWForestFill BKWForestOrder BKWForestColoring
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def rankCap (q k : ℕ) := (k+1)*(3*phase q+5)

def rankM (G : Multi n m) (q : ℕ) :
    (k : ℕ) → (S : Nodes n) → (v : Fin n) → Meter (rankCap q k) (rankOn G k S v)
  | 0,_,_ => up (charge 1 0) (by simp [rankCap])
  | k+1,S,v => by
    let cont (o : Option (Fin n)) : Meter (phase q+rankCap q k+2) (match o with
        | none => 0 | some a => if v=a then S.card else rankOn G k (S.erase a) v) := by
      cases o with
      | none => exact up (charge 1 0) (by omega)
      | some a =>
        change Meter _ (if v = a then S.card else rankOn G k (S.erase a) v)
        split
        · exact up (scan q S.card) (by omega)
        · exact up (bindM (scan q (S.erase a)) (fun T => rankM G q k T v)) (by omega)
    exact up (bindM (scan q (leaf? G S)) cont) (by simp only [rankCap,Nat.succ_mul]; omega)

def runCap (q k : ℕ) := (k+1)*(4*phase q+8)

/-- The key argument here reads from the two previously constructed vectors. -/
def runM (G : Multi n m) (L : Item n m → List C) (key : Item n m → ℕ) (q : ℕ) :
    (k : ℕ) → Meter (runCap q k) (run G L key k)
  | 0 => up (scan q (run G L key 0)) (by simp only [runCap,zero_add,one_mul]; omega)
  | k+1 => by
    let cont (w : Table n m C) : Meter (3*phase q+3) (match pick key k with
        | none => w | some i => fill G L (before key k) i w) := by
      let action (o : Option (Item n m)) : Meter (2*phase q+1) (match o with
          | none => w | some i => fill G L (before key k) i w) := by
        cases o with
        | none => exact up (charge 1 w) (by omega)
        | some i => exact up (bindM (scan q (before key k)) (fun S => scan q (fill G L S i w))) (by omega)
      exact up (bindM (scan q (pick key k)) action) (by omega)
    exact up (bindM (runM G L key q k) cont) (by simp only [runCap,Nat.succ_mul]; omega)

def cap (n m q : ℕ) :=
  scanBound n (rankCap q n) + 3*phase q + runCap q ((n+1)*(m+1)) + 6

def size (V : Input n C) (E : Input m C) := n+m+entryCount V+entryCount E+1

def measured (G : Multi n m) (V : Input n C) (E : Input m C) :
    Meter (cap n m (size V E)) (solve G V E) := by
  let q := size V E
  let output (w : Table n m C) := do
    let v ← decode w.1
    let e ← decode w.2
    pure (v,e)
  let afterRanks (r : Vector ℕ n) := bindM (scan q (Vector.ofFn fun v => key G r.get (.inl v))) fun vkeys =>
    bindM (scan q (Vector.ofFn fun e => key G r.get (.inr e))) fun ekeys =>
      bindM (runM G (lists V E) (Sum.elim vkeys.get ekeys.get) q ((n+1)*(m+1)))
        (fun w => scan q (output w))
  exact up (bindM (rowMap n (fun v => rankM G q n univ v)) afterRanks)
    (by dsimp only [cap,q]; omega)

theorem measured_agrees (G : Multi n m) (V : Input n C) (E : Input m C) :
    (measured G V E).value = solve G V E := (measured G V E).agrees

theorem polynomial (n m q : ℕ) (hn : n ≤ q) (hm : m ≤ q) :
    cap n m q ≤ 2000000*(q+1)^10 := by
  calc
    cap n m q ≤ cap q q q := by unfold cap scanBound rankCap runCap; gcongr
    _ ≤ _ := by unfold cap scanBound rankCap runCap phase; ring_nf; omega

theorem time_bound (G : Multi n m) (V : Input n C) (E : Input m C) :
    (measured G V E).clock () ≤ 2000000*(size V E+1)^10 :=
  (measured G V E).bounded.trans (polynomial n m _ (by unfold size; omega) (by unfold size; omega))

end MathPapers.Combinatorics.BKWForestTime
