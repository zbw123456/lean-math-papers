import MathPapers.Combinatorics.BKWSixEvenColor
import MathPapers.Combinatorics.BKWTotalTime

/-! Sequential scan costs, using the checked clocks of both edge solvers.
The bipartition used by each attempted insertion is computed once. -/
set_option Elab.async false
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWSixClock
open BKWCut BKWMachine BKWVariableLists BKWVertexClock BKWTotalTime BKWRegularize
open BKWSixSubgraph BKWSixRemainder BKWSixLeaves BKWSixFactorColor BKWSixEvenColor
variable {n m q : ℕ}

def phase (q : ℕ) := 100000*(q+1)^8

theorem phase_caps (hn : n ≤ q) :
    passCap q ≤ phase q ∧ partitionCap n q ≤ phase q ∧ edgeCap q ≤ phase q ∧
    iterCap n (drainStep n q) ≤ phase q := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold phase partitionCap iterCap drainStep passCap rowCap edgeCap scanBound
  constructor
  · ring_nf; omega
  constructor
  · ring_nf; omega
  constructor <;> ring_nf <;> omega

/-- Finite table construction or validation, charged a full rectangular pass. -/
def scan (q : ℕ) (v : α) : Meter (phase q) v := up (charge (passCap q) v) (phase_caps (le_refl q)).1

def partitionRun (G : Multi n m) (q : ℕ) (hn : n ≤ q) : Meter (phase q) (BKWTotalColoring.partition G) :=
  up (partitionM G q) (phase_caps hn).2.1

theorem entry_bound {C} (L : Input m C) (k) (h : ∀ i, (L.get i).length ≤ k) : entryCount L ≤ m*k := by
  unfold entryCount
  simp only [List.length_flatMap,← List.ofFn_eq_map,Fin.sum_ofFn]
  exact (Finset.sum_le_sum (g := fun _ => k) (fun i _ => h i)).trans_eq (by simp)

theorem remaining_le (F : Vector Bool m) : (ids F).length ≤ m :=
  (List.length_filter_le ..).trans_eq List.length_finRange

def insertionM (G : Multi n m) (S : Edges m) (e) (hn : n ≤ q) :
    Meter (3*phase q+2) (if test G (insert e S) then insert e S else S) := by
  let T := insert e S
  let check := fun (b : Vector Bool n) => decide (∀ v, degree G T v ≤ 2) &&
    decide (∀ f ∈ T, b.get (G.first.get f) ≠ b.get (G.second.get f))
  let a := bindM (scan q (remaining G (exclude T))) fun H => partitionRun H q hn
  exact up (bindM a fun b => scan q (if check b then T else S)) (by omega)

def growM (G : Multi n m) (hn : n ≤ q) (xs : List (Fin m)) (S) :
    Meter (iterCap xs.length (3*phase q+2)) (grow G xs S) := by
  induction xs generalizing S with
  | nil => exact up (charge 1 S) (by simp [iterCap])
  | cons e xs ih =>
    exact up (bindM (insertionM G S e hn) ih) (by simp only [List.length_cons,iterCap,Nat.succ_mul]; omega)

def growCap (q : ℕ) := iterCap q (3*phase q+2)

def subgraphM (G : Multi n m) (T : Vector Bool m) (hn : n ≤ q) (hm : m ≤ q) :
    Meter (phase q+growCap q+1+growCap q+1) (subgraph G T) := by
  let run (xs : {l : List (Fin m) // l.length ≤ q}) (S) :=
    up (growM G hn xs.val S) (show iterCap xs.val.length (3*phase q+2) ≤ growCap q by
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right xs.property 1))
  let a : {l : List (Fin m) // l.length ≤ q} := ⟨(List.finRange m).filter T.get,(remainingBound).trans hm⟩
  let all : {l : List (Fin m) // l.length ≤ q} := ⟨List.finRange m,by simpa using hm⟩
  exact bindM (bindM (scan q a) (fun xs => run xs ∅)) (run all)
where
  remainingBound : ((List.finRange m).filter T.get).length ≤ m :=
    (List.length_filter_le ..).trans_eq List.length_finRange

def edgeColorsM (G : Multi n m) (S : Edges m) (hn : n ≤ q) (hm : 3*m ≤ q) :
    Meter (4*phase q+3) (edgeColors G S) := by
  let F := BKWSixLeaves.mask S
  let L : Input m Bool := Vector.replicate m [false,true]
  have ent : entryCount L ≤ m*2 := entry_bound L 2 (by simp [L,Vector.get])
  let a := bindM (scan q (remaining G (exclude S))) fun H => partitionRun H q hn
  let b := bindM a fun s => scan q (BKWBipartitePart.bipartite G F (Vector.ofFn s.get))
  exact up (bindM b fun B => up (bipM B L (q := q) (by omega)) (phase_caps hn).2.2.1) (by omega)

def residualM (G : Multi n m) (D : ℕ) (F : Vector Bool m) (v : Vector (Fin (budget D)) n)
    (p : Vector (Fin (budget D)) m) (hn : n+m+m*budget D ≤ q) : Meter (4*phase q+3) (BKWSixRemainder.finish G D F v p) := by
  let H := remaining G F
  let E := lists G F v
  have sm := remaining_le F
  have length (i) : (E.get i).length ≤ budget D := by
    simpa only [E,lists,row_get,List.length_finRange] using List.length_filter_le (l := List.finRange (budget D))
      (p := fun c => decide (2 ≤ c.val ∧ c ≠ v.get (G.first.get (row F i)) ∧ c ≠ v.get (G.second.get (row F i))))
  have size := (entry_bound E (budget D) length).trans (Nat.mul_le_mul_right _ sm)
  let E' : {L : Input (ids F).length (Fin (budget D)) // n+(ids F).length+entryCount L ≤ q} := ⟨E,by omega⟩
  let a := bindM (scan q H) (fun H' => bindM (scan q E') (fun L => up (generalM H' L.val L.property) (phase_caps (n := n) (by omega : n ≤ q)).2.2.1))
  exact up (bindM a fun w => scan q (w.map (fun z => (v,stitch F p z)))) (by omega)

def lowM (G : Multi n m) {D} (h : 2 ≤ D) (S : Edges m) (c : Vector Bool m)
    (a : Fin n → Fin (budget D-2)) (hn : n+m+m*budget D ≤ q) :
    Meter (6*phase q+5) (fromEdges G h S c a) := by
  let v := scan q (vertexRows G h S c a)
  let p := scan q (Vector.ofFn (lowCode h ∘ c.get))
  exact up (bindM v fun w => bindM p (fun u => residualM G D _ w u hn)) (by omega)

def factorCap (q : ℕ) := 20*phase q+2*growCap q+20

/-- The higher-colour routine is supplied with its own clock. -/
def factorM (G : Multi n m) {D} (h : 2 ≤ D) (T : Vector Bool m)
    (a : Edges m → Fin n → Fin (budget D-2)) (upper : ∀ S, Meter (3*phase q+2) (a S))
    (size : n+m+m*budget D ≤ q) :
    Meter (factorCap q) (fromFactor G h T a) := by
  have budget2 : 2 ≤ budget D := by unfold budget; omega
  have sm := Nat.mul_le_mul_left m budget2
  let run (S : Edges m) := bindM (edgeColorsM G S (q := q) (by omega) (by omega)) fun (o : Option (Vector Bool m)) =>
    (show Meter (3*phase q+2+(6*phase q+5)+1) (o.bind (fun c => fromEdges G h S c (a S))) from by
      cases o with
      | none => exact up (charge 1 none) (by omega)
      | some c => exact bindM (upper S) (fun b => lowM G h S c b size))
  exact up (bindM (subgraphM G T (q := q) (by omega) (by omega)) run) (by unfold factorCap; omega)

end MathPapers.Combinatorics.BKWSixClock
