import MathPapers.Combinatorics.BKWPrimeCells
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Order.Interval.Finset.Fin

/-! Each star has one conflict per unordered pair, and every cyclic block
has two stars and one factor for each opposite-shore vertex. -/
namespace MathPapers.Combinatorics.BKWPrimeDegree

open Finset MvPolynomial BKWPrimeNorm BKWPrimeCells BKWPrimeFoldedTerms
open scoped BigOperators

def pairs (n : ℕ) := ∑ i : Fin (n+2), (Ioi i).card

theorem pair_count (n : ℕ) : pairs n + pairs n = (n+2)*(n+1) := by
  have reverse := Equiv.sum_comp (Fin.revPerm (n:=n+2)) (fun i => (Ioi i).card)
  unfold pairs
  conv_lhs => rhs; rw [←reverse]
  rw [←sum_add_distrib]
  have unit (i : Fin (n+2)) : (Ioi i).card + (Ioi (Fin.revPerm i)).card = n+1 := by
    simp only [Fin.card_Ioi,Fin.revPerm_apply]
    change n+2-1-i.val + (n+2-1-((n+2)-(i.val+1))) = n+1
    have bound := i.isLt
    omega
  simp [unit]

def perBlock (n : ℕ) := (n+2)*(n+1)+(n+1)

theorem degree_bound (n : ℕ) : (polynomial n).totalDegree ≤ (n+1)*perBlock n := by
  have one (u v : Object n) : ((X u-X v : MvPolynomial (Object n) ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have cl (v : Fin (n+2) → Object n) : (star (R := ℤ) v).totalDegree ≤ pairs n := by
    apply (totalDegree_finset_prod _ _).trans
    apply sum_le_sum
    intro i _
    exact (totalDegree_finset_prod _ _).trans ((sum_le_sum fun j _ => one (v j) (v i)).trans_eq (by simp))
  have cross := (totalDegree_finset_prod univ (fun j : Index n => (X (rightNode j)-X (leftNode 0) : MvPolynomial (Object n) ℤ))).trans
    (sum_le_sum fun j _ => one (rightNode j) (leftNode 0))
  have small : (block n : MvPolynomial (Object n) ℤ).totalDegree ≤ perBlock n := by
    unfold perBlock
    rw [←pair_count]
    exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add (cl _) (cl _)))
      (cross.trans_eq (by simp [Index])))
  apply (totalDegree_finset_prod _ _).trans
  exact (sum_le_sum (fun k _ => (totalDegree_rename_le (shift k) (block n)).trans small)).trans_eq (by simp [Index])

theorem target_degree (n : ℕ) : (lift (n:=n) (target n)).degree = (n+1)*perBlock n := by
  change (lift (n:=n) (target n)).sum (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_prod_type]
  simp [lift_apply,target,Slot,Fintype.sum_sum_type,BKWPrimeFoldedTerms.read,perBlock]
  ring

end MathPapers.Combinatorics.BKWPrimeDegree
