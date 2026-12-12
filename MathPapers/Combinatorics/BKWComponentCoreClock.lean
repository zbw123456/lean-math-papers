import MathPapers.Combinatorics.BKWComponentClock

/-! Composition with the measured 2-core and leaf-restoration routines.
The core is located once and its numbering is reused for restoration. -/
namespace MathPapers.Combinatorics.BKWComponentCoreClock
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentTables
open BKWMachine BKWVertexClock BKWTrimRows BKWComponentWork
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def restore (G : Multi n m) (V : Input n C) (E : Input m C) (S : Nodes n) (q : ℕ)
    (answer : Option (Vector C (size S) × Vector C (size (rows G S)))) :
    Meter (BKWCoreTime.afterCap n m q) (answer.bind (fun z =>
      BKWCoreTime.result (BKWCoreFill.restoreOn G (lists V E) (seed G S z.1 z.2) n univ))) := by
  cases answer with
  | none => exact up (charge 1 none) (by unfold BKWCoreTime.afterCap; omega)
  | some z => exact BKWCoreTime.afterM G V E S z.1 z.2 q

def run (G : Multi n m) (V : Input n C) (E : Input m C) :=
  let q := n+m+entries V+entries E+1
  let f := BKWCoreTime.findM G q n univ
  let S := f.value
  let p := BKWComponentClock.run (induced G S) (takeInput S V) (takeInput (rows G S) E)
  let r := restore G V E S q p.1
  (r.value, f.clock ()+3*BKWSixClock.phase q+p.2+r.clock ()+3)

theorem agrees (G : Multi n m) (V : Input n C) (E : Input m C) :
    (run G V E).1=BKWComponentCore.paint G V E := by
  let process (S : Nodes n) := (BKWComponentTables.solve (induced G S) (takeInput S V)
    (takeInput (rows G S) E)).1.bind fun z =>
      BKWCoreTime.result (BKWCoreFill.restoreOn G (lists V E) (seed G S z.1 z.2) n univ)
  simp only [run,(restore ..).agrees,BKWComponentClock.agrees]
  exact congrArg process (BKWCoreTime.findM G (n+m+entries V+entries E+1) n univ).agrees

omit [DecidableEq C] in
theorem entries_le (S : Nodes n) (V : Input n C) : entries (takeInput S V)≤entries V := by
  rw [input_subset]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  simp

def bound (q : ℕ) := 2000000*(q+1)^10 + 3*BKWSixClock.phase q +
  600000*(q+1)^9+q*ceiling 29 10+q*13+3

theorem nine (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component (BKWCoreTransfer.graph G) univ x) ≤ 9) (V : Input n C) (E : Input m C) :
    (run G V E).2 ≤ bound (n+m+entries V+entries E+1) := by
  let q := n+m+entries V+entries E+1
  let f := BKWCoreTime.findM G q n univ
  let S := f.value
  let H := induced G S
  let V' := takeInput S V
  let E' := takeInput (rows G S) E
  let p := BKWComponentClock.run H V' E'
  let r := restore G V E S q p.1
  have eq : S=core G := f.agrees
  have localord : ∀ x,size (component H univ x)≤9 := by
    change ∀ x,size (component (induced G S) univ x)≤9
    rw [eq]; exact ord
  have cnt := BKWComponentClock.nine H (BKWCubicSmallOrder.induced_simple G S hs) (s ∘ embed S)
    (BKWCoreCircuits.induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) localord V' E'
  have nv := size_le S
  have ne := size_le (rows G S)
  have vn : size S≤q := by dsimp [q]; omega
  have total : size S+size (rows G S)+1≤q+1 := by dsimp [q]; omega
  have lists : entries V'+entries E'≤q := by
    have := Nat.add_le_add (entries_le S V) (entries_le (rows G S) E)
    change entries (takeInput S V)+entries (takeInput (rows G S) E)≤n+m+entries V+entries E+1; omega
  have c : p.2≤600000*(q+1)^9+q*ceiling 29 10+q*13 := by
    apply cnt.trans
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _))
      (Nat.mul_le_mul_right _ vn)) (Nat.mul_le_mul_right _ lists)
  have fc := f.bounded
  have rc := r.bounded
  have over := BKWCoreTime.overhead n m q (by dsimp [q]; omega) (by dsimp [q]; omega)
  change f.clock ()+3*BKWSixClock.phase q+p.2+r.clock ()+3≤bound q
  unfold bound; omega

theorem colored (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component (BKWCoreTransfer.graph G) univ x) ≤ 9) (V : Input n C) (E : Input m C)
    (hv : ∀ x,BKWShannon.maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e,BKWShannon.maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z,(run G V E).1=some z ∧ totalLegal G V E z ∧ (run G V E).2≤bound (n+m+entries V+entries E+1) := by
  obtain ⟨z,out,ok⟩ := BKWComponentCore.correct G hs s bp ord V E hv he
  exact ⟨z,(agrees ..).trans out,ok,nine G hs s bp ord V E⟩

end MathPapers.Combinatorics.BKWComponentCoreClock
