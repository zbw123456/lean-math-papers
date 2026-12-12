import MathPapers.Combinatorics.JMSSmallPolynomial

/-! A unique contributing term for the 3-site pattern. -/
namespace MathPapers.Combinatorics.JMSSmallTri
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleCoefficient JMSSmallStates JMSSmallPolynomial

def chosen : Site 1 → Term := ![11,45,25]

def delta : Fin 6 → Site 1 → ℕ := ![![0,1,2],![1,2,0],![2,0,1],![0,2,1],![1,0,2],![2,1,0]]

def sign : Fin 6 → ℤ := ![1,1,1,-1,-1,-1]

noncomputable def target : Slot 1 →₀ ℕ := powers chosen + JMSSmallPolynomial.lift (delta 0)

noncomputable def poly : Poly 1 := polynomial 1 * extra delta sign

set_option maxHeartbeats 2400000 in
theorem unique (a : Fin 6) (w : Site 1 → Term)
    (yes : powers w + JMSSmallPolynomial.lift (delta a) = target) : a = 0 ∧ w = chosen := by
  have bound0 : 1 + delta a 0 ≤ target (0,2) ∧ target (0,2) ≤ 3 + delta a 0 := by
    change 1 + delta a 0 ≤ 3 ∧ 3 ≤ 3 + delta a 0
    fin_cases a <;> decide
  obtain ⟨step0,eq0⟩ := transition w _ _ yes 0 bound0
  have tab0 := tri0 (w 0) (state (w 1)) step0
  change (row (w 0)).t + delta a 0 = 3 at eq0
  have bound1 : 1 + delta a 1 ≤ target (1,2) ∧ target (1,2) ≤ 3 + delta a 1 := by
    change 1 + delta a 1 ≤ 3 ∧ 3 ≤ 3 + delta a 1
    fin_cases a <;> decide
  obtain ⟨step1,eq1⟩ := transition w _ _ yes 1 bound1
  have tab1 := tri1 (w 1) (state (w 2)) step1
  change (row (w 1)).t + delta a 1 = 3 at eq1
  have bound2 : 0 + delta a 2 ≤ target (2,2) ∧ target (2,2) ≤ 2 + delta a 2 := by
    change 0 + delta a 2 ≤ 2 ∧ 2 ≤ 2 + delta a 2
    fin_cases a <;> decide
  obtain ⟨step2,eq2⟩ := transition w _ _ yes 2 bound2
  have tab2 := tri2 (w 2) (state (w 0)) step2
  change (row (w 2)).t + delta a 2 = 2 at eq2
  have possibilities :
    (a = 0 ∧ delta a 0 = 0 ∧ delta a 1 = 1 ∧ delta a 2 = 2) ∨
    (a = 1 ∧ delta a 0 = 1 ∧ delta a 1 = 2 ∧ delta a 2 = 0) ∨
    (a = 2 ∧ delta a 0 = 2 ∧ delta a 1 = 0 ∧ delta a 2 = 1) ∨
    (a = 3 ∧ delta a 0 = 0 ∧ delta a 1 = 2 ∧ delta a 2 = 1) ∨
    (a = 4 ∧ delta a 0 = 1 ∧ delta a 1 = 0 ∧ delta a 2 = 2) ∨
    (a = 5 ∧ delta a 0 = 2 ∧ delta a 1 = 1 ∧ delta a 2 = 0) := by
    fin_cases a <;> decide
  clear yes bound0 bound1 bound2 step0 step1 step2
  unfold Term State at *
  have result : a = 0 ∧ w 0 = 11 ∧ w 1 = 45 ∧ w 2 = 25 := by omega
  obtain ⟨ok,h0,h1,h2⟩ := result
  refine ⟨ok,?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem coefficient : poly.coeff target = -1 := by
  rw [poly,JMSSmallPolynomial.single delta sign target 0 chosen rfl unique]
  simp only [weight,Site,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

end MathPapers.Combinatorics.JMSSmallTri
