import MathPapers.Combinatorics.JMSSmallPolynomial

/-! A unique contributing term for the 4-site pattern. -/
namespace MathPapers.Combinatorics.JMSSmallQuad
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleCoefficient JMSSmallStates JMSSmallPolynomial

def chosen : Site 2 → Term := ![12,33,24,24]

def delta : Fin 4 → Site 2 → ℕ := ![![0,0,1,1],![1,1,0,0],![1,0,0,1],![0,1,1,0]]

def sign : Fin 4 → ℤ := ![1,1,-1,-1]

noncomputable def target : Slot 2 →₀ ℕ := powers chosen + JMSSmallPolynomial.lift (delta 0)

noncomputable def poly : Poly 2 := polynomial 2 * extra delta sign

set_option maxHeartbeats 2400000 in
theorem unique (a : Fin 4) (w : Site 2 → Term)
    (yes : powers w + JMSSmallPolynomial.lift (delta a) = target) : a = 0 ∧ w = chosen := by
  have bound0 : 1 + delta a 0 ≤ target (0,2) ∧ target (0,2) ≤ 2 + delta a 0 := by
    change 1 + delta a 0 ≤ 2 ∧ 2 ≤ 2 + delta a 0
    fin_cases a <;> decide
  obtain ⟨step0,eq0⟩ := transition w _ _ yes 0 bound0
  have tab0 := quad0 (w 0) (state (w 1)) step0
  change (row (w 0)).t + delta a 0 = 2 at eq0
  have bound1 : 1 + delta a 1 ≤ target (1,2) ∧ target (1,2) ≤ 2 + delta a 1 := by
    change 1 + delta a 1 ≤ 2 ∧ 2 ≤ 2 + delta a 1
    fin_cases a <;> decide
  obtain ⟨step1,eq1⟩ := transition w _ _ yes 1 bound1
  have tab1 := quad1 (w 1) (state (w 2)) step1
  change (row (w 1)).t + delta a 1 = 2 at eq1
  have bound2 : 1 + delta a 2 ≤ target (2,2) ∧ target (2,2) ≤ 2 + delta a 2 := by
    change 1 + delta a 2 ≤ 2 ∧ 2 ≤ 2 + delta a 2
    fin_cases a <;> decide
  obtain ⟨step2,eq2⟩ := transition w _ _ yes 2 bound2
  have tab2 := quad2 (w 2) (state (w 3)) step2
  change (row (w 2)).t + delta a 2 = 2 at eq2
  have bound3 : 1 + delta a 3 ≤ target (3,2) ∧ target (3,2) ≤ 2 + delta a 3 := by
    change 1 + delta a 3 ≤ 2 ∧ 2 ≤ 2 + delta a 3
    fin_cases a <;> decide
  obtain ⟨step3,eq3⟩ := transition w _ _ yes 3 bound3
  have tab3 := quad3 (w 3) (state (w 0)) step3
  change (row (w 3)).t + delta a 3 = 2 at eq3
  have possibilities :
    (a = 0 ∧ delta a 0 = 0 ∧ delta a 1 = 0 ∧ delta a 2 = 1 ∧ delta a 3 = 1) ∨
    (a = 1 ∧ delta a 0 = 1 ∧ delta a 1 = 1 ∧ delta a 2 = 0 ∧ delta a 3 = 0) ∨
    (a = 2 ∧ delta a 0 = 1 ∧ delta a 1 = 0 ∧ delta a 2 = 0 ∧ delta a 3 = 1) ∨
    (a = 3 ∧ delta a 0 = 0 ∧ delta a 1 = 1 ∧ delta a 2 = 1 ∧ delta a 3 = 0) := by
    fin_cases a <;> decide
  clear yes bound0 bound1 bound2 bound3 step0 step1 step2 step3
  unfold Term State at *
  have result : a = 0 ∧ w 0 = 12 ∧ w 1 = 33 ∧ w 2 = 24 ∧ w 3 = 24 := by omega
  obtain ⟨ok,h0,h1,h2,h3⟩ := result
  refine ⟨ok,?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem coefficient : poly.coeff target = -1 := by
  rw [poly,JMSSmallPolynomial.single delta sign target 0 chosen rfl unique]
  simp only [weight,Site,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

end MathPapers.Combinatorics.JMSSmallQuad
