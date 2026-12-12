import MathPapers.Combinatorics.JMSCycleLists

/-! Shift the exponent from the halfedge at position one to edge zero.
Exactly three signed walks remain, two of which cancel. -/
namespace MathPapers.Combinatorics.JMSThickStates
open JMSCycleTerm JMSCycleWalk
variable {n : ℕ}

def arc (p : ℕ) (r : Term) (j : State) :=
  (row r).v + j.val/4 = 3 ∧ (row r).b + j.val%4 = (if p = 0 then 4 else 3) ∧
  (row r).t = (if p = 1 then 0 else 1)

instance (p r j) : Decidable (arc p r j) := by unfold arc; infer_instance

def Walk (w : Site n → Term) :=
  ∀ i, arc i.val (w i) (state (w (finRotate (n+2) i)))

set_option maxRecDepth 8192 in
theorem start (r : Term) (j : State) (h : arc 0 r j) :
    (r = 46 ∧ j = 1) ∨ (r = 20 ∧ j = 2) ∨ (r = 24 ∧ j = 5) := by
  revert h j r
  decide

set_option maxRecDepth 8192 in
theorem second (r : Term) (j : State) (h : arc 1 r j) (ne : j ≠ 1) :
    (state r = 1 → r = 47 ∧ j = 0) ∧ (state r = 2 → r = 35 ∧ j = 4) ∧
      (state r = 5 → r = 25 ∧ j = 4) := by
  revert ne h j r
  decide

set_option maxRecDepth 8192 in
theorem regular (r : Term) (j : State) (h : arc 2 r j) :
    state r ≠ 1 ∧ (state r = 0 → r = 46 ∧ j = 0) ∧
      (j ≠ 1 → state r = 4 → r = 24 ∧ j = 4) := by
  revert h j r
  decide

theorem step (w : Site n → Term) (ok : Walk w) (i : Site n) (large : 2 ≤ i.val) :
    arc 2 (w i) (state (w (finRotate (n+2) i))) := by
  simpa [arc,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega] using ok i

theorem no_one (w : Site n → Term) (ok : Walk w) (i : Site n) (nz : i.val ≠ 0) :
    state (w (finRotate (n+2) i)) ≠ 1 := by
  let j := finRotate (n+2) i
  have rot : j.val = (if i = Fin.last (n+1) then 0 else i.val+1) := coe_finRotate i
  by_cases first : j.val = 0
  · have h : arc 0 (w j) (state (w (finRotate (n+2) j))) := by rw [← first]; exact ok j
    change state (w j) ≠ 1
    rcases start _ _ h with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> decide
  exact (regular _ _ (step w ok j (by split at rot <;> omega))).1

end MathPapers.Combinatorics.JMSThickStates
