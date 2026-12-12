import MathPapers.Combinatorics.BKWElevenFiveDelta
import Mathlib.Tactic.Ring

/-! Delete three comparisons in one column of the square and isolate
their Vandermonde factor. -/
namespace MathPapers.Combinatorics.BKWElevenFiveCut
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph BKWElevenFiveSwap
abbrev Pair := I × Fin 6 × Fin 6

def pairs : Finset Pair := univ.filter (fun p => p.2.1<p.2.2)
def removed : Finset Pair := {(3,1,2),(3,1,4),(3,2,4)}
def node (k : I) (i : Fin 6) := shift k (colNodes i)
noncomputable def factor (p : Pair) : Poly := X (node p.1 p.2.2)-X (node p.1 p.2.1)
noncomputable def residual : Poly := (∏ k, rows k) * (∏ p ∈ pairs \ removed, factor p) * ∏ k, cross k

theorem col_prod : (∏ k, cols k) = ∏ p ∈ pairs, factor p := by
  simp only [pairs,prod_filter,Fintype.prod_prod_type,cols,clique,map_prod,map_sub,rename_X,factor,node]
  apply prod_congr rfl
  intro k _
  apply prod_congr rfl
  intro i _
  rw [←prod_filter]
  congr 1
  ext j
  simp

def A := edge 3 3
def B := edge 4 3
def Cc := edge 1 3

theorem decompose : polynomial = residual * ((X B-X A)*(X Cc-X A)*(X Cc-X B)) := by
  have eq : (∏ p ∈ removed, factor p) = (X B-X A)*(X Cc-X A)*(X Cc-X B) := by
    rw [removed,prod_insert (by decide),prod_insert (by decide),prod_singleton,←mul_assoc]
    rfl
  rw [BKWElevenFiveSwap.split,col_prod,←eq,←prod_sdiff (show removed ⊆ pairs by decide)]
  unfold residual
  ring

theorem degree : residual.totalDegree≤172 := by
  have one (u v : Cell) : (X u-X v : Poly).totalDegree≤1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have cl (k : I) : (rows k).totalDegree ≤ 15 := by
    simp only [rows,clique,map_prod,map_sub,rename_X]
    apply (totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑ i : Fin 6, ∑ _j ∈ Ioi i, 1 := sum_le_sum fun i _ =>
        (totalDegree_finset_prod _ _).trans (sum_le_sum fun j _ => one _ _)
      _ = _ := by decide
  have cr (k : I) : (cross k).totalDegree ≤ 5 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun j _ => one _ _)).trans_eq (by decide))
  have rr : (∏ k, rows k).totalDegree≤75 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun k _ => cl k)).trans_eq (by decide))
  have cc : (∏ p ∈ pairs \ removed, factor p).totalDegree≤72 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun p _ => one _ _)).trans_eq (by decide))
  have xx : (∏ k, cross k).totalDegree≤25 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun k _ => cr k)).trans_eq (by decide))
  exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add rr cc)) xx)

end MathPapers.Combinatorics.BKWElevenFiveCut
