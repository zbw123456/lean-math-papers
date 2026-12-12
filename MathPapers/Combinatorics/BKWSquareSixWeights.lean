import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Integer moment functionals for the six-by-six graph polynomial. On a
column polynomial divisible by the seven-point node polynomial, the column
functional evaluates its quotient at the prescribed missing symbol. -/
namespace MathPapers.Combinatorics.BKWSquareSixWeights

open Finset Polynomial
open scoped BigOperators

def leftWeight : Fin 7 → ℤ := ![-1,5,-10,10,-5,1,0]
def edgeWeight : Fin 7 → ℤ := ![1,-6,15,-20,15,-6,1]

def scale : ℤ := 19958400

def rightWeight : Fin 6 → Fin 13 → ℤ := ![
  ![-18107,166320,-706860,1848000,-3326400,4357584,-4264260,3136320,-1715175,677600,-182952,30240,-2310],
  ![-13860,122502,-498960,1247400,-2148300,2702700,-2555784,1829520,-980100,381150,-101640,16632,-1260],
  ![-10710,90720,-351615,831600,-1351350,1607760,-1448370,997920,-519750,198000,-51975,8400,-630],
  ![-8400,68040,-249480,551980,-831600,914760,-766920,498960,-249480,92400,-23760,3780,-280],
  ![-6720,52080,-180180,369600,-506385,498960,-374220,221760,-103950,36960,-9240,1440,-105],
  ![-5502,40950,-133980,254100,-311850,264924,-166320,83160,-34650,11550,-2772,420,-30]]

def base (x : ℤ) := ∏ j : Fin 7, (x-j.val)

theorem left_moment (k : ℕ) (bound : k≤5) : (∑ z, leftWeight z * (z.val : ℤ)^k) = if k=5 then 120 else 0 :=
  (by decide : ∀ t : Fin 6, (∑ z, leftWeight z * (z.val : ℤ)^t.val) = if t.val=5 then 120 else 0) ⟨k,by omega⟩

theorem edge_moment (k : ℕ) (bound : k≤6) : (∑ z, edgeWeight z * (z.val : ℤ)^k) = if k=6 then 720 else 0 :=
  (by decide : ∀ t : Fin 7, (∑ z, edgeWeight z * (z.val : ℤ)^t.val) = if t.val=6 then 720 else 0) ⟨k,by omega⟩

theorem right_moment (j : Fin 6) (k : ℕ) (bound : k≤7) :
    (∑ z, rightWeight j z * (z.val : ℤ)^k) = if k=7 then scale else 0 :=
  (by decide : ∀ i : Fin 6, ∀ t : Fin 8, (∑ z, rightWeight i z * (z.val : ℤ)^t.val) = if t.val=7 then scale else 0) j ⟨k,by omega⟩

theorem divided_moment (j : Fin 6) (k : ℕ) (bound : k≤5) :
    (∑ z, rightWeight j z * base z.val * (z.val : ℤ)^k) = scale * (j.val : ℤ)^k :=
  (by decide : ∀ i : Fin 6, ∀ t : Fin 6, (∑ z, rightWeight i z * base z.val * (z.val : ℤ)^t.val) = scale * (i.val : ℤ)^t.val) j ⟨k,by omega⟩

theorem divided_eval (j : Fin 6) (Q : ℤ[X]) (bound : Q.natDegree≤5) :
    (∑ z, rightWeight j z * base z.val * Q.eval (z.val : ℤ)) = scale * Q.eval (j.val : ℤ) := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  have low := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans bound
  simp_rw [mul_left_comm (rightWeight j _ * _) (Q.coeff _),←Finset.mul_sum]
  rw [divided_moment j k low]
  ring

end MathPapers.Combinatorics.BKWSquareSixWeights
