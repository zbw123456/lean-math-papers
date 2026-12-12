import MathPapers.Combinatorics.AlonTarsi

/-! The 48 signed monomials of one four-item Vandermonde times one
vertex difference. Every term is checked by a polynomial identity below. -/
namespace MathPapers.Combinatorics.JMSCycleTerm
open Finset

abbrev Term := Fin 48
abbrev State := Fin 8

structure Entry where
  a : ℕ
  u : ℕ
  v : ℕ
  b : ℕ
  t : ℕ
  sign : ℤ

def row (r : Term) : Entry :=
  match r.val with
  | 0 => ⟨0,3,1,2,1,1⟩
  | 1 => ⟨1,2,3,0,1,-1⟩
  | 2 => ⟨0,3,3,0,1,-1⟩
  | 3 => ⟨1,2,1,0,3,1⟩
  | 4 => ⟨1,3,1,0,2,-1⟩
  | 5 => ⟨1,3,2,0,1,1⟩
  | 6 => ⟨1,3,2,1,0,-1⟩
  | 7 => ⟨1,2,0,1,3,-1⟩
  | 8 => ⟨1,3,0,1,2,1⟩
  | 9 => ⟨1,3,0,2,1,-1⟩
  | 10 => ⟨1,3,1,2,0,1⟩
  | 11 => ⟨1,1,0,2,3,1⟩
  | 12 => ⟨1,1,0,3,2,-1⟩
  | 13 => ⟨1,2,0,3,1,1⟩
  | 14 => ⟨1,2,1,3,0,-1⟩
  | 15 => ⟨1,1,2,0,3,-1⟩
  | 16 => ⟨1,1,3,0,2,1⟩
  | 17 => ⟨1,2,3,1,0,1⟩
  | 18 => ⟨1,0,2,1,3,1⟩
  | 19 => ⟨1,0,3,1,2,-1⟩
  | 20 => ⟨1,0,3,2,1,1⟩
  | 21 => ⟨1,1,3,2,0,-1⟩
  | 22 => ⟨1,0,1,2,3,-1⟩
  | 23 => ⟨1,0,1,3,2,1⟩
  | 24 => ⟨1,0,2,3,1,-1⟩
  | 25 => ⟨1,1,2,3,0,1⟩
  | 26 => ⟨0,2,2,0,3,-1⟩
  | 27 => ⟨0,3,2,0,2,1⟩
  | 28 => ⟨0,3,3,1,0,1⟩
  | 29 => ⟨0,2,1,1,3,1⟩
  | 30 => ⟨0,3,1,1,2,-1⟩
  | 31 => ⟨0,3,2,2,0,-1⟩
  | 32 => ⟨0,1,1,2,3,-1⟩
  | 33 => ⟨0,1,1,3,2,1⟩
  | 34 => ⟨0,2,1,3,1,-1⟩
  | 35 => ⟨0,2,2,3,0,1⟩
  | 36 => ⟨0,1,3,0,3,1⟩
  | 37 => ⟨0,1,4,0,2,-1⟩
  | 38 => ⟨0,2,4,0,1,1⟩
  | 39 => ⟨0,2,4,1,0,-1⟩
  | 40 => ⟨0,0,3,1,3,-1⟩
  | 41 => ⟨0,0,4,1,2,1⟩
  | 42 => ⟨0,0,4,2,1,-1⟩
  | 43 => ⟨0,1,4,2,0,1⟩
  | 44 => ⟨0,0,2,2,3,1⟩
  | 45 => ⟨0,0,2,3,2,-1⟩
  | 46 => ⟨0,0,3,3,1,1⟩
  | _ => ⟨0,1,3,3,0,-1⟩

def state (r : Term) : State :=
  ⟨4*(row r).a+(row r).u,by revert r; decide⟩

theorem recover (r : Term) :
    (state r).val/4 = (row r).a ∧ (state r).val%4 = (row r).u := by revert r; decide

def fits (special : Bool) (r : Term) (j : State) :=
  (row r).v + j.val/4 = (if special then 2 else 3) ∧
  (row r).b + j.val%4 = (if special then 4 else 3) ∧ (row r).t = 1

instance (s r j) : Decidable (fits s r j) := by unfold fits; infer_instance

set_option maxRecDepth 8192 in
theorem special (r : Term) (j : State) (h : fits true r j) :
    j = 5 ∨ j = 1 ∨ (r = 0 ∧ j = 6) := by
  revert h j r
  decide

set_option maxRecDepth 8192 in
theorem live (r : Term) (j : State) (h : fits false r j) :
    state r ≠ 5 ∧ state r ≠ 1 ∧
      (state r = 6 → r = 1 ∧ j = 3) ∧ (state r = 3 → r = 2 ∧ j = 3) := by
  revert h j r
  decide

end MathPapers.Combinatorics.JMSCycleTerm
