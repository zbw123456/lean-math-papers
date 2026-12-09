import MathPapers.Combinatorics.BKWFullAlgorithm
import MathPapers.Combinatorics.BKWMatchingWire

/-! A suspended, executable program. Its sole request is the specified
perfect-matching bit. The interpreter follows just the returned branch. -/
namespace MathPapers.Combinatorics.BKWQueryProgram
open BKWMatchingInterface BKWMatchingSearch BKWCut BKWSixCompletion BKWSixRemainder BKWInducedTotal
open BKWCoreAlgorithm BKWFullAlgorithm BKWSixFactorColor BKWSixEvenColor BKWTheoremSix
open BKWPaletteJoin BKWBridgeGlue BKWCutSearch BKWSixBoundary BKWVertexTheorem

inductive Program (α : Type) where
  | done (a : α)
  | ask (n : ℕ) (rows : List (Pair n)) (next : Bool → Program α)

def seq (x : Program α) (f : α → Program β) : Program β :=
  match x with
  | .done a => f a
  | .ask n rows next => .ask n rows (fun b => seq (next b) f)

def eval (d : Decision) : Program α → α
  | .done a => a
  | .ask n rows next => eval d (next (d n rows))

theorem eval_seq (d : Decision) (x : Program α) (f : α → Program β) : eval d (seq x f) = eval d (f (eval d x)) := by
  induction x with
  | done => rfl
  | ask n xs next ih => exact ih _

def deleteRows {n} : List (Pair n) → List (Pair n) → Program (List (Pair n))
  | [], keep => .done keep
  | e::es, keep =>
    let drop := keep.filter (· != e)
    .ask n drop (fun yes => deleteRows es (if yes then drop else keep))

theorem eval_delete (d : Decision) {n} (xs keep : List (Pair n)) : eval d (deleteRows xs keep) = prune d xs keep := by
  induction xs generalizing keep with
  | nil => rfl
  | cons e xs ih => exact ih _

def findFactor (G : BKWCut.Multi n m) : Program (Vector Bool m) :=
  let rows := BKWFactorSearch.rows G
  let a := BKWFactorSearch.numbered n m
  seq (deleteRows rows rows) fun kept => .done (BKWTuttePorts.extract (fun x => a.symm (partner kept (a x))))

theorem eval_factor (d : Decision) (G : Multi n m) : eval d (findFactor G) = BKWFactorSearch.factor d G := by
  simp only [findFactor,eval_seq,eval,eval_delete,BKWFactorSearch.factor]

def kernel (G : Multi n m) (D : ℕ) (two : 2 ≤ D) : Program (Option (Colors n m (budget D))) := by
  if e : D = 2 then exact e ▸ .done (degreeTwo G) else
  if f : D = 3 then
    subst D
    exact if ordinary G (cyclic G) then .done (some (cyclic G)) else
      match BKWVariableLists.decode (table G (palette n 3)) with
      | none => .done none
      | some v =>
        let miss := deficit G 3
        let H := complete G miss
        seq (findFactor H) fun T => .done ((fromFactor H (D := 3) (by decide) T (fun _ => duplicate v.get)).map (restrictColor miss))
  else
    let miss := deficit G D
    let H := complete G miss
    exact seq (findFactor H) fun T => .done ((colorFactor H D (by omega) T).map (restrictColor miss))

theorem eval_kernel (d : Decision) (G : Multi n m) (D : ℕ) (two : 2 ≤ D) :
    eval d (kernel G D two) = BKWCoreAlgorithm.solve d G D two := by
  by_cases e : D = 2
  · subst D; rfl
  by_cases f : D = 3
  · subst D
    by_cases good : ordinary G (cyclic G)
    · simp [kernel,BKWCoreAlgorithm.solve,cubic,good,eval]
    · cases hv : BKWVariableLists.decode (table G (palette n 3)) <;>
        simp [kernel,BKWCoreAlgorithm.solve,cubic,good,hv,eval_seq,eval_factor,eval]
  · simp only [kernel,BKWCoreAlgorithm.solve,dif_neg e,dif_neg f,eval_seq,eval_factor,eval]

def tree (D : ℕ) (two : 2 ≤ D) : ℕ → {n m : ℕ} → (G : Multi n m) → Program (Option (Colors n m (budget D)))
  | 0,_,_,_ => .done none
  | fuel+1,_,_,G =>
    match cuts G with
    | none => kernel G D two
    | some T =>
      let s := side T
      seq (tree D two fuel (induced G (shore s false))) fun l =>
      seq (tree D two fuel (induced G (shore s true))) fun r =>
      .done (combine G D s l r)

theorem eval_tree (d : Decision) (D) (two : 2 ≤ D) (fuel : ℕ) (G : Multi n m) :
    eval d (tree D two fuel G) = run d D two fuel G := by
  induction fuel generalizing n m with
  | zero => rfl
  | succ k ih =>
    cases a : cuts G <;> simp only [tree,run,a,eval_kernel,eval_seq,eval,ih]

theorem program_correct (d : Decision) (ok : correct d) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    ∃ w, eval d (tree _ two (n+1) G) = some w ∧ ordinary G w := by
  rw [eval_tree]; exact algorithm_correct d ok G two

end MathPapers.Combinatorics.BKWQueryProgram
