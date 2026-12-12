import MathPapers.Combinatorics.JMSSmallTri
import MathPapers.Combinatorics.JMSSmallQuad

/-! The additional factors enforce the conflicts at common outside neighbours. -/
namespace MathPapers.Combinatorics.JMSSmallDegree
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSSmallPolynomial
variable {n : ℕ}

noncomputable def h (i : Site n) : Poly n := variableAt i 2

theorem tri : extra JMSSmallTri.delta JMSSmallTri.sign =
    (h 1-h 0)*(h 2-h 0)*(h 2-h 1) := by
  simp only [extra,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,half,Site,Fin.prod_univ_succ,
    Fin.prod_univ_zero,mul_one]
  norm_num [JMSSmallTri.delta,JMSSmallTri.sign,h,Fin.succ]
  ring!

theorem quad : extra JMSSmallQuad.delta JMSSmallQuad.sign =
    (h 2-h 0)*(h 3-h 1) := by
  simp only [extra,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,half,Site,Fin.prod_univ_succ,
    Fin.prod_univ_zero,mul_one]
  norm_num [JMSSmallQuad.delta,JMSSmallQuad.sign,h,Fin.succ]
  ring!

theorem one (i j : Site n) : (h i - h j).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp [h,variableAt,totalDegree_X])

theorem top (q : Poly n) (g : Slot n →₀ ℕ) {k} (d : q.totalDegree ≤ k)
    (degree : g.degree = (n+2)*7+k) (nz : (polynomial n*q).coeff g = -1) :
    (polynomial n*q).totalDegree = g.degree := by
  have good : (polynomial n*q).coeff g ≠ 0 := by rw [nz]; decide
  apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr good))
  change _ ≤ g.degree
  rw [degree]
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add _ d
  apply (totalDegree_finset_prod ..).trans
  exact (sum_le_sum (fun i _ => JMSCycleGrid.cell_degree i)).trans_eq (by simp [Site])

theorem tri_top : JMSSmallTri.poly.totalDegree = JMSSmallTri.target.degree := by
  apply top _ _ (k := 3) _ _ JMSSmallTri.coefficient
  · rw [tri]
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add (one ..) (one ..))) (one ..))
  · change Finsupp.sum JMSSmallTri.target (fun _ x => x) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_prod_type]
    simp only [Site,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    rfl

theorem quad_top : JMSSmallQuad.poly.totalDegree = JMSSmallQuad.target.degree := by
  apply top _ _ (k := 2) _ _ JMSSmallQuad.coefficient
  · rw [quad]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (one ..) (one ..))
  · change Finsupp.sum JMSSmallQuad.target (fun _ x => x) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_prod_type]
    simp only [Site,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    rfl

end MathPapers.Combinatorics.JMSSmallDegree
