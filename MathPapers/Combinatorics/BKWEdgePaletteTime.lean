import MathPapers.Combinatorics.BKWEdgePaletteRestrict
import MathPapers.Combinatorics.BKWEdgePaletteMaximum
import MathPapers.Combinatorics.BKWSixClock

/-! Scan accounting includes both shore selections, the two endpoint trims, and BKW Theorem 3. -/
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWEdgePaletteTime
open Finset BKWCut BKWMachine BKWVariableLists BKWTotalColoring BKWVertexClock BKWTotalTime
open BKWSixClock (phase scan)
open MZNCompleteBipartite (pickRows edgeStage)
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def listCap (n q : ℕ) := scanBound n (3*phase q+3) + phase q+1

/-- The scan forming a row may first compute a forbidden set; the second scan chooses its first surviving entry. -/
def picksM (q : ℕ) (rows : Fin n → List C) (make : ∀ i, Meter (2*phase q+1) (rows i)) :
    Meter (listCap n q) (pickRows rows ∅) := by
  let select (i) := bindM (make i) fun cs => scan q (cs.find? fun c => decide (c ∉ (∅ : Finset C)))
  exact up (bindM (rowMap n select) fun v => scan q (decode v)) (by unfold listCap scanBound; ring_nf; omega)

def chooseCap (n q : ℕ) := 2*listCap n q+1

def paintM (G : Multi n m) (side : Fin n → Bool) (R : Input n C) (q : ℕ) :
    Meter (chooseCap n q) (BKWLocalShore.paint G side R) := by
  let last (o : Option (Vector C n)) : Meter (listCap n q) (o.bind fun v => pickRows (BKWLocalShore.remaining G side R v) ∅) := by
    cases o with
    | none => exact up (charge 1 none) (by unfold listCap; omega)
    | some v =>
      apply picksM q
      intro x
      cases h : side x with
      | false => exact retag (up (scan q [v.get x]) (by omega)) (by simp [BKWLocalShore.remaining,h])
      | true =>
        exact retag (up (bindM (scan q (BKWLocalShore.banned G v x)) fun F => scan q ((R.get x).filter fun c => decide (c ∉ F))) (by omega))
          (by simp [BKWLocalShore.remaining,h])
  exact up (bindM (picksM q R.get (fun i => up (scan q (R.get i)) (by omega))) last) (by unfold chooseCap; omega)

def filterCap (n q : ℕ) := scanBound n (2*phase q+1)

def filterM (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (q : ℕ) :
    Meter (filterCap n q) (BKWEdgePalette.reduced G side V E) := by
  apply rowMap
  intro x
  cases h : side x with
  | true => exact up (scan q (V.get x)) (by omega)
  | false => exact up (bindM (scan q (BKWEdgePalette.excluded G E x)) fun F =>
      scan q ((V.get x).filter fun c => decide (c ∉ F))) (by omega)

def localCap (n q : ℕ) := filterCap n q + (chooseCap n q + (phase q + (edgesCap n q + phase q+1)+1) + 1)+1

def localM (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (q : ℕ)
    (h : n+m+entryCount E ≤ q) : Meter (localCap n q) (BKWEdgePalette.solve G side V E) := by
  let finish (o : Option (Vector C n)) : Meter (phase q + (edgesCap n q + phase q+1)+1) (o.bind fun v =>
      (edgeStage G (trim G E v)).bind fun w => some (v,w)) := by
    cases o with
    | none => exact up (charge 1 none) (by omega)
    | some v =>
      let rows : {T : Input m C // n+m+entryCount T ≤ q} := ⟨trim G E v,by have := trim_entries G E v; omega⟩
      exact bindM (scan q rows) fun T => bindM (edgesM true G T.val T.property) fun o =>
        scan q (o.bind fun w => some (v,w))
  exact bindM (filterM G side V E q) fun R => bindM (paintM G side R q) finish

def fullCap (n q : ℕ) := partitionCap n q + localCap n q + 1

def fullM (G : Multi n m) (V : Input n C) (E : Input m C) (q : ℕ) (h : n+m+entryCount E ≤ q) :
    Meter (fullCap n q) (BKWEdgePaletteCommon.solve G V E) :=
  bindM (partitionM G q) fun s => localM G s.get V E q h

def paletteSize (V : Input n C) (E : Input m C) (P : Finset C) := n+m+entryCount V+entryCount E+P.card+1

def measured (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) :
    Meter (phase (paletteSize V E P) + fullCap n (paletteSize V E P) + 1) (BKWEdgePaletteRestrict.solve G V E P) := by
  let q := paletteSize V E P
  let K := BKWEdgePaletteRestrict.restrictRows E fun _ => P
  have sub : entryCount K ≤ entryCount E := by
    apply BKWBipartitePart.entry_mono
    intro e
    simp [K,BKWEdgePaletteRestrict.restrictRows,Vector.get,List.length_filter_le]
  let input : {T : Input m C // n+m+entryCount T ≤ q} := ⟨K,by dsimp [q,paletteSize]; omega⟩
  exact bindM (scan q input) fun T => fullM G V T.val q T.property

theorem agrees (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) :
    (measured G V E P).value = BKWEdgePaletteRestrict.solve G V E P := (measured G V E P).agrees

theorem polynomial (n q : ℕ) (hn : n ≤ q) : phase q + fullCap n q + 1 ≤ 3000000*(q+1)^10 := by
  calc _ ≤ phase q + fullCap q q + 1 := by
         unfold fullCap localCap filterCap chooseCap listCap edgesCap partitionCap iterCap scanBound; gcongr
       _ ≤ _ := by
         unfold fullCap localCap filterCap chooseCap listCap phase edgesCap partitionCap iterCap scanBound passCap rowCap edgeCap
         ring_nf; omega

theorem time_bound (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) :
    (measured G V E P).clock () ≤ 3000000*(paletteSize V E P+1)^10 :=
  (measured G V E P).bounded.trans (polynomial n _ (by unfold paletteSize; omega))

def tightSize (V : Input n C) (E : Input m C) := n+m+entryCount V+entryCount E+1

def measured_tight (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) :
    Meter (localCap n (tightSize V E)) (BKWEdgePalette.solve G side V E) :=
  localM G side V E _ (by unfold tightSize; omega)

theorem tight_time_bound (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) :
    (measured_tight G side V E).clock () ≤ 3000000*(tightSize V E+1)^10 := by
  have h := polynomial n (tightSize V E) (by unfold tightSize; omega)
  unfold fullCap at h
  exact (measured_tight G side V E).bounded.trans (by omega)

def measured_maximum (G : Multi n m) (z : Fin n) (V : Input n C) (E : Input m C) :
    Meter (fullCap n (tightSize V E)) (BKWEdgePalette.solve G (BKWEdgePaletteMaximum.sameSide G z) V E) :=
  bindM (partitionM G (tightSize V E)) fun b => localM G (fun x => b.get x == b.get z) V E _ (by unfold tightSize; omega)

theorem maximum_time_bound (G : Multi n m) (z : Fin n) (V : Input n C) (E : Input m C) :
    (measured_maximum G z V E).clock () ≤ 3000000*(tightSize V E+1)^10 := by
  have h := polynomial n (tightSize V E) (by unfold tightSize; omega)
  exact (measured_maximum G z V E).bounded.trans (by omega)

end MathPapers.Combinatorics.BKWEdgePaletteTime
