import MathPapers.Combinatorics.JMSCycleCoefficient

/-! The seven inequalities per site include all total-colouring conflicts.
The halfedges have no additional conflicts with each other. -/
namespace MathPapers.Combinatorics.JMSCycleGrid
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCycleIdentity JMSCyclePolynomial JMSCycleCoefficient
variable {n : ℕ}

theorem cell_degree (i : Site n) : (localBlock i).totalDegree ≤ 7 := by
  have one (i j : Site n) (a b : Fin 3) : (variableAt i a - variableAt j b).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp [variableAt,totalDegree_X])
  unfold localBlock block
  dsimp only
  have join {p q : Poly n} {a b : ℕ} (u : p.totalDegree ≤ a) (v : q.totalDegree ≤ b) :
      (p*q).totalDegree ≤ a+b := (totalDegree_mul ..).trans (Nat.add_le_add u v)
  exact join (join (join (join (join (join (one ..) (one ..)) (one ..)) (one ..)) (one ..)) (one ..)) (one ..)

theorem target_degree (n : ℕ) : (target n).degree = (n+2)*7 := by
  change Finsupp.sum (target n) (fun _ v => v) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_prod_type]
  have at_site (i : Site n) : (∑ j : Fin 3, target n (i,j)) = 7 := by
    by_cases h : i.val = 0 <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
      simp [target,h] <;> split <;> decide
  simp_rw [at_site]
  simp [Site]

theorem top (n : ℕ) : (polynomial n).totalDegree = (target n).degree := by
  have nz : (polynomial n).coeff (target n) ≠ 0 := by rw [coefficient]; exact pow_ne_zero _ (by decide)
  apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr nz))
  change _ ≤ (target n).degree
  rw [target_degree]
  apply (totalDegree_finset_prod ..).trans
  exact (sum_le_sum (fun i _ => cell_degree i)).trans_eq (by simp [Site])

def Proper {C : Type*} (f : Slot n → C) := ∀ i : Site n,
  let j := (finRotate (n+2)).symm i
  f (j,0) ≠ f (i,0) ∧ f (j,1) ≠ f (i,0) ∧ f (j,1) ≠ f (i,1) ∧
  f (i,0) ≠ f (i,1) ∧ f (i,2) ≠ f (j,1) ∧ f (i,2) ≠ f (i,0) ∧ f (i,2) ≠ f (i,1)

theorem nonzero (f : Slot n → ℤ) (nz : eval f (polynomial n) ≠ 0) : Proper f := by
  rw [polynomial,map_prod] at nz
  intro i
  have h := prod_ne_zero_iff.mp nz i (mem_univ _)
  simpa only [localBlock,block,variableAt,map_mul,map_sub,eval_X,mul_ne_zero_iff,sub_ne_zero,and_assoc] using h

theorem grid (L : Slot n → Finset ℤ) (room : ∀ i, target n i < (L i).card) :
    ∃ f, (∀ i, f i ∈ L i) ∧ Proper f := by
  have nz : (polynomial n).coeff (target n) ≠ 0 := by rw [coefficient]; exact pow_ne_zero _ (by decide)
  obtain ⟨f,mem,h⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ nz (top n) L room
  exact ⟨f,mem,nonzero f h⟩

end MathPapers.Combinatorics.JMSCycleGrid
