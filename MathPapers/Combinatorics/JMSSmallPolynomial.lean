import MathPapers.Combinatorics.JMSSmallStates

/-! Multiply the cycle polynomial by a signed sum of halfedge monomials. -/
namespace MathPapers.Combinatorics.JMSSmallPolynomial
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleCoefficient JMSSmallStates
variable {n k : ℕ}

noncomputable def lift (d : Site n → ℕ) : Slot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => if p.2 = 2 then d p.1 else 0

noncomputable def extra (d : Fin k → Site n → ℕ) (s : Fin k → ℤ) : Poly n :=
  ∑ r, monomial (lift (d r)) (s r)

theorem half (d : Site n → ℕ) (s : ℤ) :
    monomial (lift d) s = C s * ∏ i, variableAt i 2 ^ d i := by
  rw [monomial_eq,Finsupp.prod_fintype]
  · rw [Fintype.prod_prod_type]
    congr 1
    apply prod_congr rfl
    intro i _
    simp [Fin.prod_univ_succ,lift,variableAt]
  · intro j; exact pow_zero _

theorem entry (d : Site n → ℕ) (s : ℤ) (g : Slot n →₀ ℕ) :
    (polynomial n * monomial (lift d) s).coeff g =
      ∑ w : Site n → Term, if powers w + lift d = g then weight w * s else 0 := by
  rw [expanded,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro w _
  rw [collect,monomial_mul,coeff_monomial]

theorem single (d : Fin k → Site n → ℕ) (s : Fin k → ℤ) (g : Slot n →₀ ℕ)
    (r : Fin k) (v : Site n → Term) (yes : powers v + lift (d r) = g)
    (only : ∀ a w, powers w + lift (d a) = g → a = r ∧ w = v) :
    (polynomial n * extra d s).coeff g = weight v * s r := by
  rw [extra,mul_sum,coeff_sum]
  simp_rw [entry]
  rw [sum_eq_single r]
  · rw [sum_eq_single v]
    · simp [yes]
    · intro w _ ne
      exact if_neg fun h => ne (only r w h).2
    · simp
  · intro a _ ne
    apply sum_eq_zero
    intro w _
    exact if_neg fun h => ne (only a w h).1
  · simp

theorem transition (w : Site n → Term) (d : Site n → ℕ) (g : Slot n →₀ ℕ)
    (yes : powers w + lift d = g) (i : Site n) {lo hi} (bound : lo + d i ≤ g (i,2) ∧ g (i,2) ≤ hi + d i) :
    step (g (i,0)) (g (i,1)) lo hi (w i) (state (w (finRotate (n+2) i))) ∧
      (row (w i)).t + d i = g (i,2) := by
  obtain ⟨a,b⟩ := recover (w (finRotate (n+2) i))
  have eq : (row (w i)).t + d i = g (i,2) := by rw [←yes]; rfl
  refine ⟨⟨?_,?_,by omega,by omega⟩,eq⟩
  · rw [a,←yes]; rfl
  · rw [b,←yes]; rfl

end MathPapers.Combinatorics.JMSSmallPolynomial
