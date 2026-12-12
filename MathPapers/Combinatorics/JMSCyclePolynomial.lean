import MathPapers.Combinatorics.JMSCycleIdentity
import MathPapers.Combinatorics.JMSCycleWalk

/-! The previous two exponents are carried across the cyclic boundary.
Every local block contributes seven linear differences. -/
namespace MathPapers.Combinatorics.JMSCyclePolynomial
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCycleIdentity
variable {n : ℕ}

abbrev Slot (n : ℕ) := Site n × Fin 3
abbrev Poly (n : ℕ) := MvPolynomial (Slot n) ℤ

noncomputable def target (n : ℕ) : Slot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p =>
    if p.2 = 0 then (if p.1.val = 0 then 2 else 3)
    else if p.2 = 1 then (if p.1.val = 0 then 4 else 3) else 1

noncomputable def powers (w : Site n → Term) : Slot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p =>
    let r := row (w p.1)
    let s := row (w (finRotate (n+2) p.1))
    if p.2 = 0 then r.v + s.a else if p.2 = 1 then r.b + s.u else r.t

theorem powers_iff (w : Site n → Term) : powers w = target n ↔ Valid w := by
  have eq (i : Site n) : fits (decide (i.val = 0)) (w i) (state (w (finRotate (n+2) i))) ↔
      powers w (i,0) = target n (i,0) ∧ powers w (i,1) = target n (i,1) ∧ powers w (i,2) = target n (i,2) := by
    obtain ⟨a,b⟩ := recover (w (finRotate (n+2) i))
    unfold fits; rw [a,b]; simp [powers,target]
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

noncomputable def variableAt (i : Site n) (k : Fin 3) : Poly n := X (i,k)

noncomputable def localBlock (i : Site n) : Poly n :=
  let j := (finRotate (n+2)).symm i
  block (variableAt j 0) (variableAt j 1) (variableAt i 0) (variableAt i 1) (variableAt i 2)

noncomputable def localMon (i : Site n) (r : Term) : Poly n :=
  let j := (finRotate (n+2)).symm i
  mon (variableAt j 0) (variableAt j 1) (variableAt i 0) (variableAt i 1) (variableAt i 2) r

noncomputable def polynomial (n : ℕ) : Poly n := ∏ i : Site n, localBlock i

theorem expanded (n : ℕ) :
    polynomial n = ∑ w : Site n → Term, ∏ i, localMon i (w i) := by
  rw [←Fintype.prod_sum (fun i r => localMon (n := n) i r)]
  exact prod_congr rfl fun _ _ => expansion ..

end MathPapers.Combinatorics.JMSCyclePolynomial
