import MathPapers.Combinatorics.BKWTheoremNine
import MathPapers.Combinatorics.BKWEightTime
import MathPapers.Combinatorics.BKWSevenTime

/-! Sequential clock for the same two public algorithms. The structural
search and bipartite solver retain their established clocks. -/
set_option Elab.async false
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWNineTime
open Finset BKWCut BKWMachine BKWVariableLists BKWVertexClock BKWSixClock BKWSevenPaint BKWSevenState
open BKWSevenBatch BKWSevenSearchTime BKWSevenSolverTime BKWNineRestriction BKWNineExtension BKWNineSearch
variable {n m q : ℕ} {C : Type*} [DecidableEq C]

def scanCap (q : ℕ) := phase q+passes q (phase q)+1
def witnessCap (q : ℕ) := 10^7*(q+1)^11
def selectCap (q : ℕ) := 2*scanCap q+witnessCap q+8*phase q+12

def findRows (k : ℕ) (p : Fin k → Bool) (fit : k≤q) : Meter (scanCap q) ((List.finRange k).find? p) := by
  let xs : {xs : List (Fin k) // xs.length≤q} := ⟨List.finRange k,by simpa using fit⟩
  exact bindM (scan q xs) fun ys => findM ys.val p (fun x => scan q (p x)) ys.property

def witnessM (G : Multi n m) (A : Finset (Fin m)) (sz : n+m≤q) :
    Meter (phase q+witnessCap q+1+phase q+1) (unpack G A (BKWTheoremEight.search (compact G A))) := by
  have fit : size (support G A)+size A≤q := (Nat.add_le_add (size_le _) (size_le _)).trans sz
  have le : BKWEightTime.fullCap (size (support G A)+size A) ≤ witnessCap q :=
    (BKWEightTime.polynomial _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) _))
  let found := bindM (scan q (compact G A)) fun H => up (BKWEightTime.run H) le
  exact mapScan q found (unpack G A)

def chooseM (G : Multi n m) (S : Active n m) (sz : n+m≤q) : Meter (selectCap q) (choose G S) := by
  let A := edges S
  let endCost := phase q+witnessCap q+1+phase q+1
  let afterLeaf (o : Option (Fin m)) : Meter endCost (match o with
    | some e => Step.one (.inr e) | none => unpack G A (BKWTheoremEight.search (compact G A))) := by
    cases o with
    | none => exact witnessM G A sz
    | some e => exact up (charge 1 _) (by dsimp [endCost]; omega)
  let afterVertex (o : Option (Fin n)) : Meter (scanCap q+endCost+1)
      (match o with | some v => Step.one (.inl v) | none => match leaf G A with
      | some e => Step.one (.inr e) | none => unpack G A (BKWTheoremEight.search (compact G A))) := by
    cases o with
    | none =>
      exact bindM (findRows m (fun e => decide (e∈A ∧ min (degree G A (G.first.get e)) (degree G A (G.second.get e))≤1)) (by omega : m≤q)) afterLeaf
    | some v => exact up (charge 1 _) (by omega)
  let branch (b : Bool) : Meter (scanCap q+(scanCap q+endCost+1)+1) (if b then Step.done else
      match smallVertex G S with | some v => Step.one (.inl v) | none => match leaf G A with
      | some e => Step.one (.inr e) | none => unpack G A (BKWTheoremEight.search (compact G A))) := by
    cases b with
    | true => exact up (charge 1 _) (by omega)
    | false =>
      exact bindM (findRows n (fun v => decide (Sum.inl v∈S ∧ degree G (edges S) v≤6)) (by omega : n≤q)) afterVertex
  simpa only [BKWNineSearch.choose,decide_eq_true_eq] using
    up (bindM (scan q (decide (S=∅))) branch) (show _≤selectCap q by dsimp [selectCap,endCost]; omega)

def roundCap (q : ℕ) := selectCap q+callCap q+6*phase q+10
def totalCap (q : ℕ) := 3*phase q+iterCap q (roundCap q)+5

def runM (G : Multi n m) (L : Item n m → List C) (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) :
    (j : ℕ) → (S : Active n m) → Meter (iterCap j (roundCap q)) (BKWTheoremNine.run G L j S)
  | 0,_ => up (scan q (table (n := n) (m := m) (C := C) fun _ => none)) (by simp [iterCap,roundCap]; omega)
  | j+1,S => by
    let K := phase q+iterCap j (roundCap q)+1+phase q+1+callCap q+2
    let step (action : Step n m) : Meter K (match action with
      | .done => table fun _ => none
      | .one t => fill G L (S.erase t) t (BKWTheoremNine.run G L j (S.erase t))
      | .group B U => batch G L S B (BKWSevenBlock.sideOf U) (BKWTheoremNine.run G L j (S \ tags B))) := by
      cases action with
      | done => exact up (scan q _) (by dsimp [K]; omega)
      | one t =>
        let a := bindM (scan q (S.erase t)) (runM G L sz fit j)
        exact up (mapScan q a (fill G L (S.erase t) t)) (by dsimp [K]; omega)
      | group B U =>
        let a := bindM (scan q (S \ tags B)) (runM G L sz fit j)
        exact up (bindM a fun w => bindM (scan q (BKWSevenBlock.sideOf U)) fun side => batchM G L S B side w sz fit)
          (by dsimp [K]; omega)
    exact up (bindM (chooseM G S sz) step) (by simp only [K,iterCap,Nat.succ_mul,roundCap]; omega)

def startM (G : Multi n m) (L : Item n m → List C) (eps) (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) :
    Meter (phase q+iterCap q (roundCap q)+1) (BKWTheoremNine.run G L (n+m) (BKWTheoremSeven.start n m eps)) :=
  bindM (scan q (BKWTheoremSeven.start n m eps)) fun S => up (runM G L sz fit (n+m) S)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1))

def edgeRun (G : Multi n m) (E : Input m C) : Meter (totalCap (n+m+entryCount E)) (BKWTheoremNine.edgeAlgorithm G E) := by
  let q := n+m+entryCount E
  let V : Input n C := Vector.replicate n []
  have fit (t : Item n m) : (lists V E t).length≤q := by
    cases t with
    | inl x => simp [lists,V,Vector.get]
    | inr e => exact (BKWVariableLists.row_le E e).trans (by dsimp [q]; omega)
  exact up (mapScan q (startM G (lists V E) 0 (by dsimp [q]; omega : n+m≤q) fit) (fun w => decode w.2))
    (by change _≤totalCap q; unfold totalCap; omega)

def totalRun (G : Multi n m) (V : Input n C) (E : Input m C) : Meter (totalCap (n+m+entryCount V+entryCount E))
    (BKWTheoremNine.totalAlgorithm G V E) := by
  let q := n+m+entryCount V+entryCount E
  have fit (t : Item n m) : (lists V E t).length≤q := by
    cases t with
    | inl x => exact (BKWVariableLists.row_le V x).trans (by dsimp [q]; omega)
    | inr e => exact (BKWVariableLists.row_le E e).trans (by dsimp [q]; omega)
  exact up (mapScan q (startM G (lists V E) 1 (by dsimp [q]; omega : n+m≤q) fit)
    (fun w => do let v ← decode w.1; let e ← decode w.2; pure (v,e))) (by change _≤totalCap q; unfold totalCap; omega)

theorem edge_agrees (G : Multi n m) (E : Input m C) : (edgeRun G E).value = BKWTheoremNine.edgeAlgorithm G E := (edgeRun G E).agrees

theorem total_agrees (G : Multi n m) (V : Input n C) (E : Input m C) : (totalRun G V E).value = BKWTheoremNine.totalAlgorithm G V E := (totalRun G V E).agrees

theorem polynomial (q : ℕ) : totalCap q≤10^18*(q+1)^25 := by
  unfold totalCap roundCap selectCap scanCap witnessCap passes callCap solverCap width BKWTotalTime.edgeCap
    BKWVertexTime.coreCap BKWVertexTime.trialsCap BKWVertexTime.altCap BKWVertexTime.seedCap
    BKWVertexClock.drainStep BKWVertexClock.trialCap phase iterCap passCap rowCap scanBound
  ring_nf
  omega

theorem edge_time (G : Multi n m) (E : Input m C) : (edgeRun G E).clock ()≤10^18*(n+m+entryCount E+1)^25 :=
  (edgeRun G E).bounded.trans (polynomial _)

theorem total_time (G : Multi n m) (V : Input n C) (E : Input m C) :
    (totalRun G V E).clock ()≤10^18*(n+m+entryCount V+entryCount E+1)^25 :=
  (totalRun G V E).bounded.trans (polynomial _)

end MathPapers.Combinatorics.BKWNineTime
