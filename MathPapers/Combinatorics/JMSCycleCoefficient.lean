import MathPapers.Combinatorics.JMSCyclePolynomial

/-! The exact top coefficient of the cycle-with-halfedges polynomial. -/
namespace MathPapers.Combinatorics.JMSCycleCoefficient
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCycleIdentity JMSCyclePolynomial
variable {n : ℕ}

def weight (w : Site n → Term) := ∏ i, (row (w i)).sign

theorem collect (w : Site n → Term) :
    (∏ i, localMon i (w i)) = monomial (powers w) (weight w) := by
  let rot := finRotate (n+2)
  have carry (j : Fin 3) (f : Term → ℕ) :
      (∏ i, variableAt (rot.symm i) j ^ f (w i)) = ∏ i, variableAt i j ^ f (w (rot i)) := by
    rw [←Equiv.prod_comp rot (fun i => variableAt (rot.symm i) j ^ f (w i))]
    simp only [Equiv.symm_apply_apply]
  have local_eq (i : Site n) :
      localMon i (w i) = C (row (w i)).sign *
        variableAt (rot.symm i) 0 ^ (row (w i)).a * variableAt (rot.symm i) 1 ^ (row (w i)).u *
        variableAt i 0 ^ (row (w i)).v * variableAt i 1 ^ (row (w i)).b * variableAt i 2 ^ (row (w i)).t := by
    simp [localMon,mon,rot]
  rw [monomial_eq,Finsupp.prod_fintype]
  · rw [Fintype.prod_prod_type]
    have trip (f : Fin 3 → Poly n) : (∏ j, f j) = f 0 * f 1 * f 2 := by simp [Fin.prod_univ_succ,mul_assoc]
    simp_rw [local_eq,trip]
    simp only [prod_mul_distrib,weight,map_prod,Fin.prod_univ_zero,mul_one]
    rw [carry 0 (fun r => (row r).a),carry 1 (fun r => (row r).u)]
    simp [powers,variableAt,pow_add,prod_mul_distrib,rot]
    ac_rfl
  · intro i
    exact pow_zero _

theorem picked_weight (n : ℕ) : weight (n := n) pick = (-1 : ℤ)^(n+1) := by
  have sign (i : Fin (n+1)) : (row (pick i.succ)).sign = -1 := by
    unfold pick
    split
    · simp_all
    split <;> rfl
  change (∏ i : Fin (n+2), (row (pick i)).sign) = _
  rw [Fin.prod_univ_succ]
  simp only [sign,prod_const,card_univ,Fintype.card_fin]
  rw [show (row (pick (0 : Site n))).sign = 1 by rfl,one_mul]

theorem coefficient (n : ℕ) :
    (polynomial n).coeff (target n) = (-1 : ℤ)^(n+1) := by
  rw [expanded,coeff_sum]
  simp_rw [collect,coeff_monomial]
  rw [sum_eq_single pick]
  · simp [show powers (n := n) pick = target n from (powers_iff _).mpr (exists_walk n),picked_weight]
  · intro w _ ne
    have h : powers w ≠ target n := fun eq => ne (JMSCycleWalk.unique w ((powers_iff w).mp eq))
    simp [h,Ne.symm h]
  · intro h
    exact False.elim (h (mem_univ _))

end MathPapers.Combinatorics.JMSCycleCoefficient
