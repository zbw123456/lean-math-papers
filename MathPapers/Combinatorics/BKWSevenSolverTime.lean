import MathPapers.Combinatorics.BKWSevenSearchTime

/-! The three calls that paint a whole subgraph reuse the actual clocks of
Theorems 3, 4 and 5, including the fixed four-vertex degree-list solver. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace MathPapers.Combinatorics.BKWSevenSolverTime
open Finset BKWCut BKWVariableLists BKWVertexClock BKWVertexTime BKWTotalTime BKWSixClock
open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenRegular BKWSixSubgraph BKWSixRemainder
open BKWSevenFour BKWSevenDiamond BKWBipartitePart BKWRegularize
variable {n m q : ℕ} {C : Type*} [DecidableEq C]

def width (q : ℕ) := 3*(q+1)^2
def solverCap (q : ℕ) := 1000000*(width q+1)^12+edgeCap (width q)+coreCap 4 q
def callCap (q : ℕ) := 4*phase q+solverCap q+9

theorem wide {a b k : ℕ} (h : a+b≤q) (hk : k≤b) : a+k+a*q+k*q ≤ width q := by
  have sm := Nat.mul_le_mul_right q (show a+k≤q by omega)
  unfold width
  nlinarith only [sm,h,hk,Nat.zero_le q]

theorem free_length (G : Multi n m) (L : Item n m → List C) (S : Active n m) (w : Table n m C) (t) :
    (free G L S w t).length ≤ (L t).length := List.length_filter_le ..

def mapScan (q : ℕ) {v : α} (x : Meter k v) (f : α → β) : Meter (k+phase q+1) (f v) :=
  bindM (f := f) x fun y => scan q (f y)

def batchM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m)) (s : Vector Bool n)
    (w : Table n m C) (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) : Meter (callCap q) (batch G L S B s w) := by
  let K := BKWSevenBatch.reduced G L S B w
  have bounds (e) : (K.get e).length≤q := by
    change ((BKWSevenBatch.reduced G L S B w).get e).length≤q
    rw [get_reduced]; split
    · exact (free_length ..).trans (fit _)
    · exact fit _
  have ent := entry_bound K q bounds
  let input : {I : Input m C // m+entryCount I ≤ width q} := ⟨K,by have := wide sz (le_refl m); omega⟩
  let a := bindM (scan q (bipartite G (mark B) s)) fun H => bindM (scan q input) fun I => bipM H I.val I.property
  exact up (mapScan q a (fun o => match o with | none => w | some c => (w.1,Vector.ofFn fun e => if e ∈ B then some (c.get e) else w.2.get e))) (by unfold callCap solverCap; omega)

attribute [local irreducible] BKWTotalTime.execute BKWTheoremThree.execute BKWShannon.execute

def totalM (G : Multi n m) (V : Input n C) (E : Input m C) (sz : inputSize V E ≤ width q) :
    Meter (solverCap q) (BKWTotalColoring.solve false G V E) := by
  apply up (BKWTotalTime.execute false G V E)
  have hn : n ≤ inputSize V E := by unfold inputSize; omega
  have move := Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) 12)
  exact (BKWTotalTime.cap_polynomial n _ hn).trans (move.trans (by unfold solverCap; omega))

def fallbackM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (eps) (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) :
    Meter (callCap q) (fallback G L S eps) := by
  let F := exclude (edges S)
  let H := remaining G F
  let V := Vector.ofFn fun x => L (.inl x)
  let E := originalLists L F
  have nk := remaining_le F
  have vlim := entry_bound V q (fun x => by simpa [V,row_get] using fit (.inl x))
  have elim := entry_bound E q (fun i => by simpa [E,originalLists,row_get] using fit (.inr (row F i)))
  have wide' := wide sz nk
  let pair : {I : Input n C × Input (ids F).length C // inputSize I.1 I.2 ≤ width q} := ⟨(V,E),by change n+(ids F).length+entryCount V+entryCount E ≤ width q; omega⟩
  by_cases zero : eps=0
  · simp only [fallback,if_pos zero]
    let a := bindM (scan q H) fun H' => bindM (scan q pair) fun I => generalM H' I.val.2
      (show n+(ids F).length+entryCount I.val.2 ≤ width q by have := I.property; unfold inputSize at this; omega)
    exact up (mapScan q a (fun o => match o with | none => table fun _ => none | some w => (Vector.replicate n none,liftEdge F w))) (by unfold callCap solverCap; omega)
  · simp only [fallback,if_neg zero]
    let a := bindM (scan q H) fun H' => bindM (scan q pair) fun I => totalM H' I.val.1 I.val.2 I.property
    exact up (mapScan q a (fun o => match o with | none => table fun _ => none | some (v,w) => (v.map some,liftEdge F w))) (by unfold callCap; omega)

def restoreM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (a : Vector (Item n m) 4)
    (w : Table n m C) (five : 5 ≤ q) (fit : ∀ t, (L t).length≤q) : Meter (callCap q) (restore G L S a w) := by
  let K : {T : Input 4 C // fits T q} := ⟨subLists G L S a w,fun i => by
    simp only [subLists,row_get]; exact (free_length ..).trans (fit _)⟩
  let paint := bindM (scan q K) fun T => coreM diamond q (by omega) five univ 0 T.val T.property
  exact up (bindM paint fun p => scan q (replace4 w a p)) (by unfold callCap solverCap; omega)

end MathPapers.Combinatorics.BKWSevenSolverTime
