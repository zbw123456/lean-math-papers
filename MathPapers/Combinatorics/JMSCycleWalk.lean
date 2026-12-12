import MathPapers.Combinatorics.JMSCycleTerm
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A special target exponent at the first cell forces a unique closed walk. -/
namespace MathPapers.Combinatorics.JMSCycleWalk
open Finset JMSCycleTerm
variable {n : ℕ}

abbrev Site (n : ℕ) := Fin (n+2)

def pick (i : Site n) : Term := if i.val = 0 then 0 else if i.val = 1 then 1 else 2

def Valid (w : Site n → Term) :=
  ∀ i, fits (decide (i.val = 0)) (w i) (state (w (finRotate (n+2) i)))

theorem exists_walk (n : ℕ) : Valid (n := n) pick := by
  intro i
  have rot : (finRotate (n+2) i).val = (if i = Fin.last (n+1) then 0 else i.val+1) := coe_finRotate i
  by_cases a : i.val = 0
  · have ne : i ≠ Fin.last (n+1) := by intro eq; rw [eq,Fin.val_last] at a; omega
    have b : (finRotate (n+2) i).val = 1 := by rw [rot,if_neg ne,a]
    simp only [pick,a,b]
    decide
  have b : (finRotate (n+2) i).val ≠ 1 := by split at rot <;> omega
  by_cases d : i.val = 1 <;> by_cases e : (finRotate (n+2) i).val = 0 <;>
    simp only [pick,if_pos,if_neg,a,b,d,e,decide_false] <;> decide

theorem unique (w : Site n → Term) (ok : Valid w) : w = pick := by
  have start : finRotate (n+2) (0 : Site n) = ⟨1,by omega⟩ :=
    finRotate_of_lt (k := 0) (by omega)
  let one : Site n := ⟨1,by omega⟩
  have first := ok 0
  rw [start] at first
  have step (i : Site n) (hi : i.val ≠ 0) := live (w i) (state (w (finRotate (n+2) i)))
    (by simpa only [hi,decide_false] using ok i)
  have nxt := step one (by simp [one])
  obtain ⟨zero,st⟩ : w 0 = 0 ∧ state (w one) = 6 :=
    ((special _ _ first).resolve_left nxt.1).resolve_left nxt.2.1
  obtain ⟨firstTerm,s⟩ := nxt.2.2.1 st
  have trail (j : ℕ) (hj : j+2 < n+2) : state (w ⟨j+2,hj⟩) = 3 := by
    induction j with
    | zero =>
      have next : finRotate (n+2) one = ⟨2,hj⟩ := finRotate_of_lt (k := 1) (by omega)
      exact next ▸ s
    | succ j ih =>
      have next : finRotate (n+2) ⟨j+2,by omega⟩ = ⟨j+3,hj⟩ := finRotate_of_lt (k := j+2) (by omega)
      exact next ▸ ((step ⟨j+2,by omega⟩ (by simp)).2.2.2 (ih (by omega))).2
  funext i
  match i with
  | ⟨0,h⟩ => exact zero
  | ⟨1,h⟩ => exact firstTerm
  | ⟨j+2,h⟩ =>
    have val := ((step ⟨j+2,h⟩ (by simp)).2.2.2 (trail j h)).1
    simpa [pick] using val

end MathPapers.Combinatorics.JMSCycleWalk
