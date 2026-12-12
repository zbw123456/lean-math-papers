import MathPapers.Combinatorics.JMSThickWalk

/-! The two nonconstant suffix contributions cancel. -/
namespace MathPapers.Combinatorics.JMSThickCoefficient
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleCoefficient
  JMSThickStates JMSThickWalk
variable {n : ℕ}

noncomputable def goal (n : ℕ) : Slot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p =>
    if p.2 = 0 then 3 else if p.2 = 1 then (if p.1.val = 0 then 4 else 3)
    else (if p.1.val = 1 then 0 else 1)

theorem powers_goal (w : Site n → Term) : powers w = goal n ↔ Walk w := by
  have eq (i : Site n) : arc i.val (w i) (state (w (finRotate (n+2) i))) ↔
      powers w (i,0) = goal n (i,0) ∧ powers w (i,1) = goal n (i,1) ∧ powers w (i,2) = goal n (i,2) := by
    obtain ⟨a,b⟩ := recover (w (finRotate (n+2) i))
    unfold arc
    rw [a,b]
    simp [powers,goal]
  constructor
  · intro h i
    rw [eq,h]
    exact ⟨rfl,rfl,rfl⟩
  · intro h
    ext ⟨i,j⟩
    obtain ⟨a,b,c⟩ := (eq i).mp (h i)
    fin_cases j
    · exact a
    · exact b
    · exact c

theorem signs (n : ℕ) (a b c : Term) :
    weight (n := n) (path a b c) = (row a).sign * ((row b).sign * (row c).sign^n) := by
  change (∏ i : Fin (n+2), (row (path a b c i)).sign) = _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [path]

theorem cancel (n : ℕ) :
    weight (n := n) A + (weight (n := n) B + weight (n := n) JMSThickWalk.C) = -1 := by
  unfold A B JMSThickWalk.C
  rw [signs,signs,signs]
  change (1:ℤ)*(-1*1^n) + (1*(1*(-1)^n) + (-1)*(1*(-1)^n)) = -1
  ring

theorem coefficient (n : ℕ) : (polynomial n).coeff (goal n) = -1 := by
  classical
  rw [expanded,coeff_sum]
  simp_rw [collect,coeff_monomial]
  let S : Finset (Site n → Term) := {A,B,JMSThickWalk.C}
  have ab : (A (n := n)) ≠ B := fun eq => (by
    have := congrFun eq 0; exact (by decide : (46 : Term) ≠ 20) this)
  have ac : (A (n := n)) ≠ JMSThickWalk.C := fun eq => (by
    have := congrFun eq 0; exact (by decide : (46 : Term) ≠ 24) this)
  have bc : (B (n := n)) ≠ JMSThickWalk.C := fun eq => (by
    have := congrFun eq 0; exact (by decide : (20 : Term) ≠ 24) this)
  rw [←sum_subset (subset_univ S)]
  · obtain ⟨a,b,c⟩ := good n
    have ha := (powers_goal _).mpr a
    have hb := (powers_goal _).mpr b
    have hc := (powers_goal _).mpr c
    simpa [S,ab,ac,bc,ha,hb,hc] using cancel n
  · intro w _ outside
    have bad : powers w ≠ goal n := by
      intro h
      exact outside (by simpa [S] using exhaustive w ((powers_goal w).mp h))
    simp [bad,Ne.symm bad]

end MathPapers.Combinatorics.JMSThickCoefficient
