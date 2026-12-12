import MathPapers.Combinatorics.JMSThickLists

/-! Local transition tables for triangular and quadrangular boundary patterns. -/
namespace MathPapers.Combinatorics.JMSSmallStates
open JMSCycleTerm JMSCycleWalk

def step (v b lo hi : ℕ) (r : Term) (j : State) :=
  (row r).v + j.val/4 = v ∧ (row r).b + j.val%4 = b ∧ lo ≤ (row r).t ∧ (row r).t ≤ hi

instance (v b lo hi r j) : Decidable (step v b lo hi r j) := by unfold step; infer_instance

set_option maxRecDepth 8192 in
theorem tri0 (w : Term) (j : State) (h : step 0 2 1 3 w j) :
    (w = 7 ∧ state w = 6 ∧ j = 1 ∧ (row w).t = 3) ∨
    (w = 8 ∧ state w = 7 ∧ j = 1 ∧ (row w).t = 2) ∨
    (w = 9 ∧ state w = 7 ∧ j = 0 ∧ (row w).t = 1) ∨
    (w = 11 ∧ state w = 5 ∧ j = 0 ∧ (row w).t = 3) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem tri1 (w : Term) (j : State) (h : step 3 4 1 3 w j) :
    (w = 18 ∧ state w = 4 ∧ j = 7 ∧ (row w).t = 3) ∨
    (w = 19 ∧ state w = 4 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 20 ∧ state w = 4 ∧ j = 2 ∧ (row w).t = 1) ∨
    (w = 24 ∧ state w = 4 ∧ j = 5 ∧ (row w).t = 1) ∨
    (w = 40 ∧ state w = 0 ∧ j = 3 ∧ (row w).t = 3) ∨
    (w = 44 ∧ state w = 0 ∧ j = 6 ∧ (row w).t = 3) ∨
    (w = 45 ∧ state w = 0 ∧ j = 5 ∧ (row w).t = 2) ∨
    (w = 46 ∧ state w = 0 ∧ j = 1 ∧ (row w).t = 1) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem tri2 (w : Term) (j : State) (h : step 3 4 0 2 w j) :
    (w = 6 ∧ state w = 7 ∧ j = 7 ∧ (row w).t = 0) ∨
    (w = 17 ∧ state w = 6 ∧ j = 3 ∧ (row w).t = 0) ∨
    (w = 19 ∧ state w = 4 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 20 ∧ state w = 4 ∧ j = 2 ∧ (row w).t = 1) ∨
    (w = 21 ∧ state w = 5 ∧ j = 2 ∧ (row w).t = 0) ∨
    (w = 24 ∧ state w = 4 ∧ j = 5 ∧ (row w).t = 1) ∨
    (w = 25 ∧ state w = 5 ∧ j = 5 ∧ (row w).t = 0) ∨
    (w = 28 ∧ state w = 3 ∧ j = 3 ∧ (row w).t = 0) ∨
    (w = 31 ∧ state w = 3 ∧ j = 6 ∧ (row w).t = 0) ∨
    (w = 35 ∧ state w = 2 ∧ j = 5 ∧ (row w).t = 0) ∨
    (w = 45 ∧ state w = 0 ∧ j = 5 ∧ (row w).t = 2) ∨
    (w = 46 ∧ state w = 0 ∧ j = 1 ∧ (row w).t = 1) ∨
    (w = 47 ∧ state w = 1 ∧ j = 1 ∧ (row w).t = 0) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem quad0 (w : Term) (j : State) (h : step 0 4 1 2 w j) :
    (w = 8 ∧ state w = 7 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 9 ∧ state w = 7 ∧ j = 2 ∧ (row w).t = 1) ∨
    (w = 12 ∧ state w = 5 ∧ j = 1 ∧ (row w).t = 2) ∨
    (w = 13 ∧ state w = 6 ∧ j = 1 ∧ (row w).t = 1) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem quad1 (w : Term) (j : State) (h : step 2 3 1 2 w j) :
    (w = 0 ∧ state w = 3 ∧ j = 5 ∧ (row w).t = 1) ∨
    (w = 4 ∧ state w = 7 ∧ j = 7 ∧ (row w).t = 2) ∨
    (w = 5 ∧ state w = 7 ∧ j = 3 ∧ (row w).t = 1) ∨
    (w = 23 ∧ state w = 4 ∧ j = 4 ∧ (row w).t = 2) ∨
    (w = 24 ∧ state w = 4 ∧ j = 0 ∧ (row w).t = 1) ∨
    (w = 27 ∧ state w = 3 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 30 ∧ state w = 3 ∧ j = 6 ∧ (row w).t = 2) ∨
    (w = 33 ∧ state w = 1 ∧ j = 4 ∧ (row w).t = 2) ∨
    (w = 34 ∧ state w = 2 ∧ j = 4 ∧ (row w).t = 1) ∨
    (w = 45 ∧ state w = 0 ∧ j = 0 ∧ (row w).t = 2) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem quad2 (w : Term) (j : State) (h : step 3 3 1 2 w j) :
    (w = 1 ∧ state w = 6 ∧ j = 3 ∧ (row w).t = 1) ∨
    (w = 2 ∧ state w = 3 ∧ j = 3 ∧ (row w).t = 1) ∨
    (w = 5 ∧ state w = 7 ∧ j = 7 ∧ (row w).t = 1) ∨
    (w = 16 ∧ state w = 5 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 19 ∧ state w = 4 ∧ j = 2 ∧ (row w).t = 2) ∨
    (w = 20 ∧ state w = 4 ∧ j = 1 ∧ (row w).t = 1) ∨
    (w = 24 ∧ state w = 4 ∧ j = 4 ∧ (row w).t = 1) ∨
    (w = 27 ∧ state w = 3 ∧ j = 7 ∧ (row w).t = 2) ∨
    (w = 45 ∧ state w = 0 ∧ j = 4 ∧ (row w).t = 2) ∨
    (w = 46 ∧ state w = 0 ∧ j = 0 ∧ (row w).t = 1) := by
  revert h j w
  decide

set_option maxRecDepth 8192 in
theorem quad3 (w : Term) (j : State) (h : step 3 4 1 2 w j) :
    (w = 19 ∧ state w = 4 ∧ j = 3 ∧ (row w).t = 2) ∨
    (w = 20 ∧ state w = 4 ∧ j = 2 ∧ (row w).t = 1) ∨
    (w = 24 ∧ state w = 4 ∧ j = 5 ∧ (row w).t = 1) ∨
    (w = 45 ∧ state w = 0 ∧ j = 5 ∧ (row w).t = 2) ∨
    (w = 46 ∧ state w = 0 ∧ j = 1 ∧ (row w).t = 1) := by
  revert h j w
  decide

end MathPapers.Combinatorics.JMSSmallStates
