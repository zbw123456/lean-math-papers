import MathPapers.Combinatorics.BKWCoreTime

/-! Full polynomial scan bound for bipartite cycle cores, including the core solver. -/
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWCoreCircuitsTime
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWMachine BKWVertexClock BKWVertexTime BKWTotalTime
open BKWVertexTheorem BKWCoreSets BKWCoreInduced BKWCoreTime BKWNineRestriction
open MZNCompleteBipartite (edgeStage residual)
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def supportM (G : Multi n m) (V : Input n C) (E : Input m C) (q : ℕ) (h : n+m+entryCount E ≤ q) (hv : fits V q) :
    Meter (fullCap n q) (BKWSupportLists.solve G V E) := by
  let vertexCap := passCap q + (tableCap n q + passCap q + 1) + 1
  let cont (o : Option (Vector C m)) : Meter vertexCap (o.bind fun w =>
      (decode (table G (residual G V w))).bind fun v => some (v,w)) := by
    cases o with
    | none => exact up (charge 1 none) (by unfold vertexCap; omega)
    | some w =>
      let R : {L : Input n C // fits L q} := ⟨residual G V w, fun x => by
        simpa [residual,Vector.get] using (List.length_filter_le (fun c => decide (c ∉ MZNCompleteBipartite.used G w x)) (V.get x)).trans (hv x)⟩
      exact bindM (charge (passCap q) R) fun T =>
        bindM (tableM G q (by omega) (by omega) T.val T.property) fun p => charge (passCap q) ((decode p).bind fun v => some (v,w))
  exact up (bindM (edgesM true G E h) cont) (by unfold fullCap finishCap vertexCap; omega)

def pad (q : ℕ) := 3*(q+1)^2

theorem pad_bounds (q : ℕ) : q+q+q*q ≤ pad q ∧ q ≤ pad q := by unfold pad; ring_nf; omega

def mid (G : Multi n m) (V : Input n C) (E : Input m C) (S : Nodes n) := do
  let (v,c) ← BKWSupportLists.solve (induced G S) (takeInput S V) (takeInput (rows G S) E)
  result (BKWCoreFill.restoreOn G (BKWSevenPaint.lists V E) (seed G S v c) n univ)

def bound (q : ℕ) := 1000000*(pad q+1)^12 + 2000000*(q+1)^10 + 3*BKWSixClock.phase q + 5

def measured (G : Multi n m) (V : Input n C) (E : Input m C) :
    Meter (bound (BKWCoreTime.size V E)) (BKWCoreCircuits.solve G V E) := by
  let q := BKWCoreTime.size V E
  have hn : n ≤ q := by dsimp [q,BKWCoreTime.size]; omega
  have hm : m ≤ q := by dsimp [q,BKWCoreTime.size]; omega
  let stepCap := 1000000*(pad q+1)^12 + afterCap n m q + 1 + 3*BKWSixClock.phase q + 3
  let cont (S : Nodes n) : Meter stepCap (mid G V E S) := by
    let R := rows G S
    let H := induced G S
    let K := takeInput S V
    let T := takeInput R E
    have vn := (size_le S).trans hn
    have en := (size_le R).trans hm
    have vfit : fits K (pad q) := fun x => by
      change ((takeInput S V).get x).length ≤ pad q
      rw [take_get]
      have := row_le V (embed S x)
      exact this.trans (Nat.le_trans (by dsimp [q,BKWCoreTime.size]; omega) (pad_bounds q).2)
    have efit (i) : (T.get i).length ≤ q := by
      change ((takeInput R E).get i).length ≤ q
      rw [take_get]
      exact (row_le E _).trans (by dsimp [q,BKWCoreTime.size]; omega)
    have entries := (BKWSixClock.entry_bound T q efit).trans (Nat.mul_le_mul_right q en)
    have total : BKWNineRestriction.size S+BKWNineRestriction.size R+entryCount T ≤ pad q :=
      (Nat.add_le_add (Nat.add_le_add vn en) entries).trans (pad_bounds q).1
    let vertexPack : {v : Input (BKWNineRestriction.size S) C // fits v (pad q)} := ⟨K,vfit⟩
    let edgePack : {e : Input (BKWNineRestriction.size R) C // BKWNineRestriction.size S + BKWNineRestriction.size R + entryCount e ≤ pad q} := ⟨T,total⟩
    let go (o : Option (Vector C (BKWNineRestriction.size S) × Vector C (BKWNineRestriction.size R))) :
        Meter (afterCap n m q) (o.bind fun (v,c) => result (BKWCoreFill.restoreOn G (BKWSevenPaint.lists V E) (seed G S v c) n univ)) := by
      cases o with
      | none => exact up (charge 1 none) (by unfold afterCap; omega)
      | some w => exact afterM G V E S w.1 w.2 q
    have card := cap_polynomial (BKWNineRestriction.size S) (pad q) (vn.trans (pad_bounds q).2)
    exact up (bindM (BKWSixClock.scan q H) (fun g =>
      bindM (BKWSixClock.scan q vertexPack) (fun v => bindM (BKWSixClock.scan q edgePack) (fun e =>
      bindM (supportM g v.val e.val (pad q) e.property v.property) go)))) (by unfold stepCap; omega)
  have cost := overhead n m q hn hm
  change Meter (bound q) _
  exact up (bindM (findM G q n univ) cont) (by unfold bound stepCap; omega)

theorem agrees (G : Multi n m) (V : Input n C) (E : Input m C) :
    (measured G V E).value = BKWCoreCircuits.solve G V E := (measured G V E).agrees

theorem time_bound (G : Multi n m) (V : Input n C) (E : Input m C) :
    (measured G V E).clock () ≤ bound (BKWCoreTime.size V E) := (measured G V E).bounded

end MathPapers.Combinatorics.BKWCoreCircuitsTime
