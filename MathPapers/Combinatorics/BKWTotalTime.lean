import MathPapers.Combinatorics.BKWVertexTime

/-! Whole-program bounds for vertex-first list total colouring, including extraction
of the bipartition from the ordinary endpoint rows in Corollary 5.1. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace MathPapers.Combinatorics.BKWTotalTime

open BKWMachine BKWCut BKWVertexGraph BKWBlockColors BKWReference BKWVariableLists
open BKWVertexClock BKWVertexTime BKWTotalColoring
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def partitionCap (n q : ℕ) := scanBound n (iterCap n (passCap q) +
  (passCap q + iterCap n (passCap q) + 1 + rowCap q + 1) + 1)

def partitionM (G : Multi n m) (q) : Meter (partitionCap n q) (partition G) :=
  rowMap n fun x => bindM (floodM G q Finset.univ n {x}) fun D =>
    bindM (bindM (charge (passCap q) (firstOr D x)) fun r => spreadM G q D n {r} ∅)
      fun t => charge (rowCap q) (decide (x ∈ t.1))

def edgeCap (q : ℕ) := 21000*(q+1)^5

attribute [local irreducible] BKWShannon.execute BKWTheoremThree.execute

def generalM (G : Multi n m) (K : Input m C) (h : n+m+entryCount K ≤ q) :
    Meter (edgeCap q) (BKWShannon.solve G K) :=
  ⟨⟨(BKWShannon.execute G K).value,(BKWShannon.execute G K).clock,
    (BKWShannon.time_bound G K).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 5))⟩,rfl⟩

def bipM (B : Graph m) (K : Input m C) (h : m+entryCount K ≤ q) : Meter (edgeCap q) (BKWTheoremThree.solve B K) :=
  ⟨⟨(BKWTheoremThree.execute B K).value,(BKWTheoremThree.execute B K).clock,
    (BKWTheoremThree.time_bound B K).trans (Nat.mul_le_mul (by decide : 10000 ≤ 21000) (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 5))⟩,rfl⟩

def edgesCap (n q : ℕ) := partitionCap n q + (passCap q + edgeCap q + 1) + 1

def edgesM (bip : Bool) (G : Multi n m) (K : Input m C) (h : n+m+entryCount K ≤ q) :
    Meter (edgesCap n q) (if bip then
      BKWTheoremThree.solve (BKWBipartitePart.bipartite G (Vector.replicate m true) (partition G)) K
      else BKWShannon.solve G K) := by
  cases bip with
  | false => exact up (generalM G K h) (by unfold edgesCap; omega)
  | true =>
    exact bindM (partitionM G q) fun s =>
      bindM (charge (passCap q) (BKWBipartitePart.bipartite G (Vector.replicate m true) s))
        fun B => bipM B K (by omega)

def finishCap (n q : ℕ) := passCap q + edgesCap n q + 1 + passCap q + 1

def finishM (bip : Bool) (G : Multi n m) (E : Input m C) (h : n+m+entryCount E ≤ q) (v : Vector C n) :
    Meter (finishCap n q) ((if bip then BKWTheoremThree.solve
      (BKWBipartitePart.bipartite G (Vector.replicate m true) (partition G)) (trim G E v)
      else BKWShannon.solve G (trim G E v)).map (Prod.mk v)) :=
  let K : {T : Input m C // n+m+entryCount T ≤ q} :=
    ⟨trim G E v,by have := trim_entries G E v; omega⟩
  bindM (bindM (charge (passCap q) K) fun T => edgesM bip G T.val T.property)
    fun w => charge (passCap q) (w.map (Prod.mk v))

def fullCap (n q : ℕ) := passCap q + (tableCap n q + passCap q + 1 + finishCap n q + 1) + 1

def inputSize (V : Input n C) (E : Input m C) := n+m+entryCount V+entryCount E

def execute (bip : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) :
    Meter (fullCap n (inputSize V E)) (solve bip G V E) := by
  let q := inputSize V E
  let good : fits V q := fun x => (row_le V x).trans (by dsimp [q,inputSize]; omega)
  have he : n+m+entryCount E ≤ q := by dsimp [q,inputSize]; omega
  let finish (o : Option (Vector C n)) : Meter (finishCap n q) (o.bind fun v =>
      (if bip then BKWTheoremThree.solve (BKWBipartitePart.bipartite G (Vector.replicate m true) (partition G)) (trim G E v)
       else BKWShannon.solve G (trim G E v)).map (Prod.mk v)) := by
    cases o with
    | none => exact up (charge 1 none) (by unfold finishCap; omega)
    | some v => exact finishM bip G E he v
  let rows : {T : Input n C // fits T q} := ⟨V,good⟩
  exact bindM (charge (passCap q) rows) (fun T =>
    bindM (bindM (tableM G q (by dsimp [q,inputSize]; omega) (by dsimp [q,inputSize]; omega) T.val T.property) (fun p => charge (passCap q) (decode p))) finish)

theorem execute_value (bip : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) :
    (execute bip G V E).value = solve bip G V E := (execute bip G V E).agrees

theorem cap_polynomial (n q : ℕ) (h : n ≤ q) : fullCap n q ≤ 1000000*(q+1)^12 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold fullCap tableCap pieceCap extendCap coreCap trialsCap altCap seedCap finishCap edgesCap partitionCap
    isolationStep separatorCap branchCap drainStep iterCap trialCap scanBound edgeCap passCap rowCap
  ring_nf
  omega

theorem time_bound (bip : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) :
    (execute bip G V E).clock () ≤ 1000000*(inputSize V E+1)^12 :=
  (execute bip G V E).bounded.trans (cap_polynomial _ _ (by unfold inputSize; omega))

end MathPapers.Combinatorics.BKWTotalTime
