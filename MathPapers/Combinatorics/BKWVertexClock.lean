import MathPapers.Combinatorics.BKWTotalColoring

/-! Cost semantics for the vertex solver. A metered computation carries an equality
to the unmetered program. Finite-set row passes have explicit rectangular scan
allowances; the graph searches, recursive calls and candidate loops are composed. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWVertexClock

open BKWMachine BKWCut BKWVertexGraph BKWBlockSearch BKWBlockColors BKWVertexPaint
open BKWVertexTheorem BKWVariableLists
variable {n m : ℕ} {C : Type*} [DecidableEq C]

structure Meter (k : ℕ) {α : Type*} (spec : α) extends Work k α where
  agrees : value = spec

def charge (k : ℕ) (v : α) : Meter k v := ⟨pay k v,rfl⟩

def up (x : Meter k v) (h : k ≤ j) : Meter j v := ⟨widen x.toWork h,x.agrees⟩

@[elab_without_expected_type]
def bindM {v : α} {f : α → β} (x : Meter k v) (g : ∀ a, Meter j (f a)) : Meter (k+j+1) (f v) :=
  ⟨seq x.toWork (fun a => (g a).toWork),((g x.value).agrees).trans (congrArg f x.agrees)⟩

def retag {a b : α} (x : Meter k a) (h : a = b) : Meter k b := h ▸ x

def rowMap (n : ℕ) {f : Fin n → α} (g : ∀ i, Meter k (f i)) : Meter (scanBound n k) (Vector.ofFn f) :=
  ⟨tabulate n (fun i => (g i).toWork),by
    apply Vector.ext
    intro i hi
    simpa [tabulate] using (g ⟨i,hi⟩).agrees⟩

def firstM {p : Fin n → Bool} (g : ∀ i, Meter k (p i)) : Meter (scanBound n k + 2) (firstVertex p) := by
  let y := seq (select (indices n) (fun i => (g i).toWork)) (fun xs => pay 1 xs.items.head?)
  exact ⟨y,by simp [y,seq,select,pay,indices,firstVertex,funext (fun i => (g i).agrees)]⟩

/-- A row of a simple-neighbour table, an input palette, or a set of vertex indices
has length at most q. A comparison of colours, indices or machine words costs one.
The three inner rectangular scans cover edge lookup, membership and copying. -/
def rowCap (q : ℕ) := 64*(q+1)^3

/-- Upper allowance for forming or checking a table of q rows, including a
linear number of complete row passes per row. -/
def passCap (q : ℕ) := 16*(q+1)^2*(rowCap q+4)

def iterCap (k step : ℕ) := (k+1)*(step+1)

def iterateM (step : α → α) (run : ∀ a, Meter c (step a)) :
    (k : ℕ) → (a : α) → Meter (iterCap k c) (Nat.rec (motive := fun _ => α → α) id
      (fun _ rec x => rec (step x)) k a)
  | 0,a => up (charge 1 a) (by simp [iterCap])
  | k+1,a => up (bindM (run a) (iterateM step run k)) (by simp only [iterCap,Nat.succ_mul]; omega)

def floodM (G : Multi n m) (q : ℕ) (S : Nodes n) (k) (T : Nodes n) :
    Meter (iterCap k (passCap q)) (flood G S k T) := by
  let run := iterateM (expand G S) (fun t => charge (passCap q) (expand G S t)) k T
  apply retag run
  induction k generalizing T with
  | zero => rfl
  | succ k ih => exact ih _

def spreadM (G : Multi n m) (q : ℕ) (S : Nodes n) (k) (E O : Nodes n) :
    Meter (iterCap k (passCap q)) (spread G S k E O) := by
  let step := fun (t : Nodes n × Nodes n) =>
    (t.1 ∪ S.filter (adjacentTo G t.2),t.2 ∪ S.filter (adjacentTo G t.1))
  let run := iterateM step (fun t => charge (passCap q) (step t)) k (E,O)
  apply retag run
  induction k generalizing E O with
  | zero => rfl
  | succ k ih => exact ih _ _

def branchCap (n q : ℕ) := passCap q + iterCap n (passCap q) + 1

def branchM (G : Multi n m) (q) (S : Nodes n) (a b v : Fin n) : Meter (branchCap n q) (branchSet G S a b v) :=
  bindM (charge (passCap q) (S.erase v,if a = v then b else a))
    (fun z => floodM G q z.1 n {z.2})

def separatorCap (n q : ℕ) := scanBound n (branchCap n q + passCap q + 1) + 2

def separatorM (G : Multi n m) (q) (S : Nodes n) (a b : Fin n) : Meter (separatorCap n q) (separator G S a b) :=
  firstM (fun v => bindM (branchM G q S a b v) fun t => charge (passCap q) (decide (v ∈ S ∧ t ≠ S.erase v)))

def isolationStep (n q : ℕ) := separatorCap n q + branchCap n q + passCap q + 5

def isolateM (G : Multi n m) (q) (a b : Fin n) : (k : ℕ) → (S : Nodes n) →
    Meter (iterCap k (isolationStep n q)) (isolate G a b k S)
  | 0,S => up (charge 1 S) (by simp [iterCap])
  | k+1,S => by
    let cont (o : Option (Fin n)) : Meter (branchCap n q + passCap q + 1 + iterCap k (isolationStep n q) + 1)
        (match o with | none => S | some v => isolate G a b k (insert v (branchSet G S a b v))) := by
      cases o with
      | none => exact up (charge 1 S) (by omega)
      | some v => exact bindM (bindM (branchM G q S a b v) fun t => charge (passCap q) (insert v t))
                    (isolateM G q a b k)
    exact up (bindM (separatorM G q S a b) cont) (by simp only [iterCap,Nat.succ_mul,isolationStep]; omega)

def drainStep (n q : ℕ) := scanBound n (rowCap q) + 3*passCap q + 10

def drainM (G : Multi n m) (q) (L : Input n C) : (k : ℕ) → (S : Nodes n) →
    Meter (iterCap k (drainStep n q)) (drain G L k S)
  | 0,_ => up (charge (passCap q) (Vector.replicate n none)) (by simp [iterCap,drainStep]; omega)
  | k+1,S => by
    let pred := fun x => decide (x ∈ S ∧ (nbr G S x).card < (pal L x).card)
    let cont (o : Option (Fin n)) : Meter (passCap q + iterCap k (drainStep n q) + 1 + passCap q + 1)
        (match o with | none => Vector.replicate n none | some x => paintOne G (S.erase x) L x (drain G L k (S.erase x))) := by
      cases o with
      | none => exact up (charge (passCap q) _) (by omega)
      | some x => exact bindM (bindM (charge (passCap q) (S.erase x)) (drainM G q L k))
                    (fun p => charge (passCap q) (paintOne G (S.erase x) L x p))
    exact up (bindM (firstM (fun i => charge (rowCap q) (pred i))) cont)
      (by simp only [iterCap,Nat.succ_mul,drainStep]; omega)

def trialCap (k cost test : ℕ) := (k+1)*(cost+test+5)

def trialM (test : W → Bool) (check : ∀ w, Meter j (test w)) (f : A → W) (run : ∀ a, Meter c (f a))
    (d : W) : (xs : List A) → Meter (trialCap xs.length c j) (trial test f d xs)
  | [] => up (charge 1 d) (by simp [trialCap])
  | a :: xs => by
    let cont (w : W) : Meter (j+trialCap xs.length c j+1) (if test w then w else trial test f d xs) :=
      bindM (j := trialCap xs.length c j) (f := fun b => if b then w else trial test f d xs) (check w) fun b => by
        cases b with
        | true => exact up (charge 1 w) (by unfold trialCap; nlinarith)
        | false => exact trialM test check f run d xs
    exact up (bindM (run a) cont) (by simp only [List.length_cons,trialCap,Nat.succ_mul]; omega)

end MathPapers.Combinatorics.BKWVertexClock
