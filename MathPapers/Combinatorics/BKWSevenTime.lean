import MathPapers.Combinatorics.BKWSevenSolverTime

/-! A clock for the same public functions as the correctness theorems.
No density, surface, degeneracy or girth recognition is called by the solver. -/
set_option Elab.async false
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWSevenTime
open Finset BKWVariableLists BKWCut BKWMachine BKWVertexClock BKWSixClock BKWSevenPaint BKWSevenPeel BKWSevenSearch
open BKWSevenSearchTime BKWSevenSolverTime BKWSevenBatch BKWSevenRegular BKWTheoremSeven
variable {n m q : ℕ} {C : Type*} [DecidableEq C]

def recStep (q : ℕ) := 10*(phase q+probes q+searchCap q+candidateCap q+tilesCap q+callCap q+10)
def tailCap (q j : ℕ) := iterCap j (recStep q)
def extendCap (q j : ℕ) := candidateCap q+4*phase q+tailCap q j+callCap q+8

def fillM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (t : Item n m)
    (rec : Active n m → Table n m C) (work : ∀ R, Meter (tailCap q j) (rec R)) :
    Meter (extendCap q j) (fill G L (S.erase t) t (rec (S.erase t))) :=
  up (bindM (scan q (S.erase t)) fun R => bindM (work R) (fun w => scan q (fill G L R t w)))
    (by unfold extendCap; omega)

def emptyM (q j : ℕ) : Meter (extendCap q j) (table (n := n) (m := m) (C := C) fun _ => none) :=
  up (scan q _) (by unfold extendCap; omega)

def batchStepM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (N d)
    (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) (rec : Active n m → Table n m C)
    (work : ∀ R, Meter (tailCap q j) (rec R)) :
    Meter (extendCap q j) (let c := candidate G S N d; batch G L S c.1 c.2 (rec (S \ tags c.1))) := by
  let a := bindM (candidateM G S N d (by omega : n≤q)) fun c =>
    bindM (bindM (scan q (S \ tags c.1)) work) (batchM G L S c.1 c.2 · sz fit)
  exact up a (by unfold extendCap; omega)

def tileStepM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (u e f) (five : 5≤q) (fit : ∀ t, (L t).length≤q)
    (rec : Active n m → Table n m C) (work : ∀ R, Meter (tailCap q j) (rec R)) :
    Meter (extendCap q j) (let a := BKWSevenDiamond.tile G u e f; BKWSevenFour.restore G L S a (rec (S \ BKWSevenDiamond.members a))) := by
  let a := bindM (scan q (BKWSevenDiamond.tile G u e f)) fun a =>
    bindM (bindM (scan q (S \ BKWSevenDiamond.members a)) work) (BKWSevenSolverTime.restoreM G L S a · five fit)
  exact up a (by unfold extendCap; omega)

def densityM (G : Multi n m) (L : Item n m → List C) (N eps) (sz : n+m≤q) (fit : ∀ t, (L t).length≤q) :
    (j : ℕ) → (S : Active n m) → Meter (tailCap q j) (BKWSevenAlgorithm.run G L N eps j S)
  | 0,_ => up (scan q _) (by unfold tailCap iterCap recStep; omega)
  | j+1,S => by
    let rec' := BKWSevenAlgorithm.run G L N eps j
    let work := densityM G L N eps sz fit j
    let byCut (o : Option ℕ) : Meter (extendCap q j) (match o with
        | none => table fun _ => none | some d => let c := candidate G S N d; batch G L S c.1 c.2 (rec' (S \ tags c.1))) := by
      cases o with
      | none => exact emptyM q j
      | some d => exact batchStepM G L S N d sz fit rec' work
    let room := decide (3*maxOn G S/2+2*eps ≤ N-1+eps)
    let byRoom (b : Bool) : Meter (searchCap q+extendCap q j+1)
        (if b then fallback G L S eps else (match search G L S N with
          | none => table fun _ => none | some d => let c := candidate G S N d; batch G L S c.1 c.2 (rec' (S \ tags c.1)))) := by
      cases b with
      | true => exact up (fallbackM G L S eps sz fit) (by unfold extendCap; omega)
      | false => exact bindM (searchM G L S N (by omega : n≤q) (by omega : m≤q)) byCut
    let next (o : Option (Item n m)) : Meter (phase q+(searchCap q+extendCap q j+1)+1)
        (match o with
         | some t => fill G L (S.erase t) t (rec' (S.erase t))
         | none => if room then fallback G L S eps else match search G L S N with
            | none => table fun _ => none | some d => let c := candidate G S N d; batch G L S c.1 c.2 (rec' (S \ tags c.1))) := by
      cases o with
      | none => exact bindM (scan q room) byRoom
      | some t => exact up (fillM G L S t rec' work) (by omega)
    let a := bindM (BKWSevenSearchTime.firstM G L S sz) next
    have le : phase q+probes q+1+(phase q+(searchCap q+extendCap q j+1)+1)+1 ≤ tailCap q (j+1) := by
      simp only [tailCap,extendCap,iterCap,Nat.succ_mul,recStep]; omega
    simpa only [BKWSevenAlgorithm.run,room,decide_eq_true_eq] using up a le

def greedyM (G : Multi n m) (L : Item n m → List C) (sz : n+m≤q) :
    (j : ℕ) → (S : Active n m) → Meter (tailCap q j) (greedy G L j S)
  | 0,_ => up (scan q _) (by unfold tailCap iterCap recStep; omega)
  | j+1,S => by
    let cont (o : Option (Item n m)) : Meter (extendCap q j) (match o with
      | none => table fun _ => none
      | some t => fill G L (S.erase t) t (greedy G L j (S.erase t))) := by
      cases o with
      | none => exact emptyM q j
      | some t => exact fillM G L S t _ (greedyM G L sz j)
    exact up (bindM (BKWSevenSearchTime.firstM G L S sz) cont) (by simp only [tailCap,extendCap,iterCap,Nat.succ_mul,recStep]; omega)

def fourM (G : Multi n m) (L : Item n m → List C) (sz : n+m≤q) (five : 5≤q) (fit : ∀ t, (L t).length≤q) :
    (j : ℕ) → (S : Active n m) → Meter (tailCap q j) (BKWSevenFour.run G L j S)
  | 0,_ => up (scan q _) (by unfold tailCap iterCap recStep; omega)
  | j+1,S => by
    let rec' := BKWSevenFour.run G L j
    let work := fourM G L sz five fit j
    let byTile (o : Option (Fin n × Fin m × Fin m)) : Meter (extendCap q j) (match o with
      | none => table fun _ => none | some (u,e,f) => let a := BKWSevenDiamond.tile G u e f
                                                      BKWSevenFour.restore G L S a (rec' (S \ BKWSevenDiamond.members a))) := by
      cases o with
      | none => exact emptyM q j
      | some z => exact tileStepM G L S z.1 z.2.1 z.2.2 five fit rec' work
    let byOne (o : Option (Item n m)) : Meter (tilesCap q+extendCap q j+1) (match o with
      | some t => fill G L (S.erase t) t (rec' (S.erase t))
      | none => match BKWSevenFour.findTile G S with
        | none => table fun _ => none | some (u,e,f) => let a := BKWSevenDiamond.tile G u e f
                                                        BKWSevenFour.restore G L S a (rec' (S \ BKWSevenDiamond.members a))) := by
      cases o with
      | some t => exact up (fillM G L S t rec' work) (by omega)
      | none => exact bindM (tileM G S (by omega : n≤q) (by omega : m≤q)) byTile
    let xs : {xs : List (Item n m) // xs.length≤q} := ⟨items n m,by simpa [items] using sz⟩
    let query := bindM (scan q xs) fun ys => findM ys.val _ (fun t => scan q (decide (t ∈ S ∧ (neighbors G S t).card < 4))) ys.property
    exact up (bindM query byOne) (by simp only [tailCap,extendCap,iterCap,Nat.succ_mul,recStep,probes]; omega)

def fullCap (q : ℕ) := 5*phase q+tailCap q q+callCap q+8

def tableM (sparse : Bool) (G : Multi n m) (L : Item n m → List C) (D k eps)
    (sz : n+m≤q) (five : 5≤q) (fit : ∀ t, (L t).length≤q) :
    Meter (phase q+tailCap q q+callCap q+2) (tableAlgorithm sparse G L D k eps) := by
  let cont (S : Active n m) : Meter (tailCap q q+callCap q+1)
      (if sparse then BKWSevenAlgorithm.run G L (D+k) eps (n+m) S else if eps=1 ∧ D=k then
        if D=2 then BKWSevenFour.run G L (n+m) S else fallback G L S eps else greedy G L (n+m) S) := by
    have le : tailCap q (n+m) ≤ tailCap q q := Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1)
    split
    · exact up (densityM G L (D+k) eps sz fit _ S) (by omega)
    · split
      · split
        · exact up (fourM G L sz five fit _ S) (by omega)
        · exact up (fallbackM G L S eps sz fit) (by omega)
      · exact up (greedyM G L sz _ S) (by omega)
  exact up (bindM (scan q (start n m eps)) cont) (by omega)

def size (V : Input n C) (E : Input m C) := n+m+entryCount V+entryCount E+6

omit [DecidableEq C] in
theorem row_fits (V : Input n C) (E : Input m C) (t : Item n m) : (lists V E t).length ≤ size V E := by
  cases t with
  | inl x => exact (row_le V x).trans (by unfold size; omega)
  | inr e => exact (row_le E e).trans (by unfold size; omega)

def totalRun (sparse : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) (D k : ℕ) :
    Meter (fullCap (size V E)) (totalAlgorithm sparse G V E D k) := by
  let q := size V E
  let a := tableM sparse G (lists V E) D k 1 (by unfold size; omega : n+m≤size V E)
    (by unfold size; omega) (row_fits V E)
  exact up (mapScan q a (fun w => do let v ← decode w.1; let e ← decode w.2; pure (v,e))) (by dsimp only [q,fullCap]; omega)

def edgeRun (sparse : Bool) (G : Multi n m) (E : Input m C) (D k : ℕ) :
    Meter (fullCap (n+m+entryCount E+6)) (edgeAlgorithm sparse G E D k) := by
  let q := n+m+entryCount E+6
  let V : Input n C := Vector.replicate n []
  have fit (t : Item n m) : (lists V E t).length≤q := by
    cases t with
    | inl x => simp [lists,V,Vector.get]
    | inr e => exact (row_le E e).trans (by dsimp [q]; omega)
  let a := tableM sparse G (lists V E) D k 0 (by dsimp [q]; omega : n+m≤q) (by dsimp [q]; omega) fit
  exact up (mapScan q a (fun w => decode w.2)) (by dsimp only [q,fullCap]; omega)

theorem edge_agrees (sparse : Bool) (G : Multi n m) (E : Input m C) (D k : ℕ) :
    (edgeRun sparse G E D k).value = edgeAlgorithm sparse G E D k := (edgeRun sparse G E D k).agrees

theorem total_agrees (sparse : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) (D k : ℕ) :
    (totalRun sparse G V E D k).value = totalAlgorithm sparse G V E D k := (totalRun sparse G V E D k).agrees

theorem polynomial (q : ℕ) : fullCap q ≤ 10^18*(q+1)^25 := by
  unfold fullCap tailCap recStep callCap solverCap width BKWTotalTime.edgeCap BKWVertexTime.coreCap
    BKWVertexTime.trialsCap BKWVertexTime.altCap BKWVertexTime.seedCap BKWVertexClock.drainStep
    BKWVertexClock.trialCap tilesCap searchCap candidateCap pruneStep probes passes phase iterCap passCap rowCap scanBound
  ring_nf
  omega

theorem edge_time (sparse : Bool) (G : Multi n m) (E : Input m C) (D k : ℕ) :
    (edgeRun sparse G E D k).clock () ≤ 10^18*(n+m+entryCount E+7)^25 :=
  (edgeRun sparse G E D k).bounded.trans (polynomial _)

theorem total_time (sparse : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) (D k : ℕ) :
    (totalRun sparse G V E D k).clock () ≤ 10^18*(n+m+entryCount V+entryCount E+7)^25 :=
  (totalRun sparse G V E D k).bounded.trans (polynomial _)

end MathPapers.Combinatorics.BKWSevenTime
