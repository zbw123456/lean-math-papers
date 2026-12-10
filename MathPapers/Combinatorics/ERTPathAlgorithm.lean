import MathPapers.Combinatorics.ERTThetaPairs

/-! A two-state dynamic program retains an actual internal choice sequence
for each possible start color and a fixed terminal color. The counter records
the color equality tests executed by the recurrence. -/
namespace MathPapers.Combinatorics.ERTPathAlgorithm

open ERTPathLists
variable {C : Type*}

def witness (P : Palette C) : List (Palette C) → Palette C → Bool → Bool → List Bool → Prop
  | [],Q,i,j,[] => step P Q i j
  | T::ts,Q,i,j,k::ks => step P T i k ∧ witness T ts Q k j ks
  | _,_,_,_,_ => False

theorem witness_length (P Q : Palette C) (ts : List (Palette C)) (i j : Bool) (w : List Bool)
    (ok : witness P ts Q i j w) : w.length = ts.length := by
  induction ts generalizing P i w with
  | nil => cases w <;> simp_all [witness]
  | cons T ts ih =>
    cases w with
    | nil => exact ok.elim
    | cons k ks => exact congrArg Nat.succ (ih T k ks ok.2)

structure Bank where
  left : Option (List Bool)
  right : Option (List Bool)
  tests : ℕ

def result (bank : Bank) (i : Bool) := if i then bank.right else bank.left

def advance [DecidableEq C] (P T : Palette C) (i : Bool) (old : Bank) : Option (List Bool) × ℕ :=
  let first := if P i = T false then none else old.left.map (false :: ·)
  match first with
  | some w => (some w,1)
  | none => (if P i = T true then none else old.right.map (true :: ·),2)

def table [DecidableEq C] (P : Palette C) : List (Palette C) → Palette C → Bool → Bank
  | [],Q,j => ⟨if P false = Q j then none else some [], if P true = Q j then none else some [],2⟩
  | T::ts,Q,j =>
    let old := table T ts Q j
    let l := advance P T false old
    let r := advance P T true old
    ⟨l.1,r.1,old.tests+l.2+r.2⟩

theorem advance_some [DecidableEq C] (P T : Palette C) (i : Bool) (old : Bank) {w}
    (h : (advance P T i old).1 = some w) :
    ∃ k ks, step P T i k ∧ result old k = some ks ∧ w = k::ks := by
  by_cases a : P i = T false <;> by_cases b : P i = T true <;>
    cases hl : old.left <;> cases hr : old.right <;>
    simp_all [advance,result,step]

theorem advance_exists [DecidableEq C] (P T : Palette C) (i : Bool) (old : Bank) (k : Bool) (ks : List Bool)
    (allowed : step P T i k) (picked : result old k = some ks) : ∃ w, (advance P T i old).1 = some w := by
  cases k <;> by_cases a : P i = T false <;> by_cases b : P i = T true <;>
    cases hl : old.left <;> cases hr : old.right <;> simp_all [advance,result,step]

theorem advance_tests [DecidableEq C] (P T : Palette C) (i : Bool) (old : Bank) :
    (advance P T i old).2 ≤ 2 := by
  by_cases a : P i = T false <;> cases h : old.left <;> simp [advance,a,h]

theorem table_sound [DecidableEq C] (P Q : Palette C) (ts : List (Palette C)) (i j : Bool) {w}
    (h : result (table P ts Q j) i = some w) : witness P ts Q i j w := by
  induction ts generalizing P i w with
  | nil =>
    cases i <;> cases w <;> simp_all [result,table,witness,step]
  | cons T ts ih =>
    have eq : (advance P T i (table T ts Q j)).1 = some w := by cases i <;> exact h
    obtain ⟨k,ks,edge,tail,rfl⟩ := advance_some _ _ _ _ eq
    exact ⟨edge,ih T k tail⟩

theorem table_complete [DecidableEq C] (P Q : Palette C) (ts : List (Palette C)) (i j : Bool)
    (can : path P ts Q i j) : ∃ w, result (table P ts Q j) i = some w := by
  induction ts generalizing P i with
  | nil =>
    change P i ≠ Q j at can
    cases i <;> simp [result,table,can]
  | cons T ts ih =>
    obtain ⟨k,edge,tail⟩ := can
    obtain ⟨ks,found⟩ := ih T k tail
    obtain ⟨w,ok⟩ := advance_exists P T i _ k ks edge found
    exact ⟨w,by cases i <;> exact ok⟩

theorem table_tests [DecidableEq C] (P Q : Palette C) (ts : List (Palette C)) (j : Bool) :
    (table P ts Q j).tests ≤ 4*ts.length+2 := by
  induction ts generalizing P with
  | nil => simp [table]
  | cons T ts ih =>
    have a := advance_tests P T false (table T ts Q j)
    have b := advance_tests P T true (table T ts Q j)
    have := ih T
    simp only [table,List.length_cons]
    omega

end MathPapers.Combinatorics.ERTPathAlgorithm
