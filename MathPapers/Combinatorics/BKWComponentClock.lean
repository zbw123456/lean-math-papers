import MathPapers.Combinatorics.BKWComponentCore

/-! The structural passes read vertex and edge indices, independently of
the lengths of the colour lists. The inner searches report their own work.
The clock uses the same finite-table scan model as the 2-core solver. -/
namespace MathPapers.Combinatorics.BKWComponentClock
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentTables
open BKWShannon BKWMachine BKWVertexClock BKWTrimRows BKWComponentWork
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def partitions (G : Multi n m) (q : ℕ) :
    Meter (scanBound n (iterCap n (passCap q))) (parts G) :=
  rowMap n fun x => floodM G q univ n {x}

def keys (P : Vector (Nodes n) n) (q : ℕ) : Meter (scanBound n (rowCap q)) (rootMap P) :=
  rowMap n fun x => charge (rowCap q) (if h : (P.get x).Nonempty then (P.get x).min' h else x)

/-- A finite index pass reads each original row, compacts its endpoints and
builds the seed table. Each representative additionally incurs the work
reported by its palette solver. Unselected rows only build an empty table. -/
def cellRows (G : Multi n m) (P : Vector (Nodes n) n) (K : Vector (Fin n) n)
    (V : Input n C) (E : Input m C) (q : ℕ) :=
  let a := cellMap G P K V E
  (a,scanBound n (4*BKWSixClock.phase q)+∑ x,(a.get x).2)

def finish (G : Multi n m) (K : Vector (Fin n) n) (a : Vector (Table n m C × ℕ) n) (q : ℕ) :=
  bindM (BKWSixClock.scan q (outputWith G K a)) (fun w => BKWSixClock.scan q (BKWCoreTime.result w))

def run (G : Multi n m) (V : Input n C) (E : Input m C) :=
  let q := n+m
  let p := partitions G q
  let k := keys p.value q
  let a := cellRows G p.value k.value V E q
  let z := finish G k.value a.1 q
  (z.value, p.clock () + k.clock () + a.2 + z.clock () + 3)

theorem agrees (G : Multi n m) (V : Input n C) (E : Input m C) :
    (run G V E).1=(BKWComponentTables.solve G V E).1 := by
  simp only [run,(finish ..).agrees,(keys ..).agrees,(partitions ..).agrees]
  rfl

def structural (n q : ℕ) :=
  scanBound n (iterCap n (passCap q)) + scanBound n (rowCap q) +
    scanBound n (4*BKWSixClock.phase q) + (2*BKWSixClock.phase q+1) + 3

theorem charged (G : Multi n m) (V : Input n C) (E : Input m C) :
    (run G V E).2 ≤ structural n (n+m)+(BKWComponentTables.solve G V E).2 := by
  let q := n+m
  let p := partitions G q
  let k := keys p.value q
  let a := cellRows G p.value k.value V E q
  let z := finish G k.value a.1 q
  have hp := p.bounded
  have hk := k.bounded
  have hz : z.clock () ≤ BKWSixClock.phase q + BKWSixClock.phase q + 1 := z.bounded
  have ea : a.2=scanBound n (4*BKWSixClock.phase q)+(BKWComponentTables.solve G V E).2 := by
    simp only [a,cellRows,p,k,(keys ..).agrees,(partitions ..).agrees]
    rfl
  change p.clock ()+k.clock ()+a.2+z.clock ()+3≤_
  change _ ≤ structural n q + _
  unfold structural; omega

theorem structural_polynomial {q n : ℕ} (hn : n≤q) : structural n q≤600000*(q+1)^9 := by
  calc _ ≤ structural q q := by unfold structural scanBound iterCap; gcongr
       _ ≤ _ := by unfold structural scanBound iterCap passCap rowCap BKWSixClock.phase; ring_nf; omega

theorem nine (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component G univ x) ≤ 9) (V : Input n C) (E : Input m C) :
    (run G V E).2 ≤ 600000*(n+m+1)^9+n*ceiling 29 10+(entries V+entries E)*13 := by
  apply (charged G V E).trans
  have first := structural_polynomial (show n≤n+m by omega)
  have last := BKWComponentBound.nine G hs s bp ord V E
  omega

end MathPapers.Combinatorics.BKWComponentClock
