import MathPapers.Combinatorics.BKWSquareSixBorder
import MathPapers.Combinatorics.BKWTensorDifference
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Vandermonde

/-! The six left vertices and 36 edges form the core grid. Each of the six
right vertices contributes an independent twelve-factor column polynomial. -/
namespace MathPapers.Combinatorics.BKWSquareSixPolynomial

open Finset MvPolynomial BKWSquareSixWeights BKWSquareSixColumns BKWSquareSixBorder
open scoped BigOperators

abbrev Node := Core ⊕ Side

def l (i : Side) : Node := .inl (.inl i)
def e (i j : Side) : Node := .inl (.inr (i,j))
def r (j : Side) : Node := .inr j

def vand {k : ℕ} {R : Type*} [CommRing R] (v : Fin k → R) : R := ∏ i, ∏ j ∈ Ioi i, (v j-v i)

noncomputable def corePoly : MvPolynomial Node ℤ :=
  (∏ i : Side, vand (Fin.cons (X (l i)) (fun j => X (e i j)))) * ∏ j : Side, vand (fun i => X (e i j))

noncomputable def polynomial : MvPolynomial Node ℤ := corePoly *
  ∏ j : Side, ((∏ i : Side, (X (r j)-X (e i j))) * ∏ i : Side, (X (r j)-X (l i)))

def degreeAt : Node → ℕ
  | .inl (.inl _) => 5
  | .inl (.inr _) => 6
  | .inr _ => 7

noncomputable def target : Node →₀ ℕ := Finsupp.equivFunOnFinite.symm degreeAt

theorem target_apply (v : Node) : target v = degreeAt v := Finsupp.equivFunOnFinite_symm_apply_toFun _ _

theorem target_sum : (∑ v, target v)=288 := by simp only [target_apply]; decide

theorem degree_bound : polynomial.totalDegree ≤ 288 := by
  have one (u v : Node) : ((X u-X v : MvPolynomial Node ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have clique {k : ℕ} (u : Fin k → Node) : (vand (fun i => X (u i)) : MvPolynomial Node ℤ).totalDegree ≤ ∑ i : Fin k, (Ioi i).card := by
    apply (totalDegree_finset_prod _ _).trans
    apply sum_le_sum
    intro i _
    exact (totalDegree_finset_prod _ _).trans ((sum_le_sum fun j _ => one (u j) (u i)).trans_eq (by simp))
  have star (i : Side) : (vand (Fin.cons (X (l i)) (fun j => X (e i j))) : MvPolynomial Node ℤ).totalDegree ≤ 21 := by
    convert (clique (Fin.cons (l i) (e i))).trans_eq (by decide : (∑ i : Fin 7, (Ioi i).card)=21) using 1
  have col (j : Side) := (clique (fun i => e i j)).trans_eq (by decide : (∑ i : Side, (Ioi i).card)=15)
  have core : corePoly.totalDegree ≤ 216 := (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_finset_prod _ _).trans ((sum_le_sum fun i _ => star i).trans_eq (by decide : (∑ _ : Side, 21)=126)))
    ((totalDegree_finset_prod _ _).trans ((sum_le_sum fun j _ => col j).trans_eq (by decide : (∑ _ : Side, 15)=90))))
  have six (j : Side) (v : Side → Node) : ((∏ i, (X (r j)-X (v i))) : MvPolynomial Node ℤ).totalDegree ≤ 6 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum fun i _ => one _ _).trans_eq (by decide : (∑ _ : Side,1)=6))
  exact (totalDegree_mul _ _).trans (add_le_add core ((totalDegree_finset_prod _ _).trans ((sum_le_sum fun j _ =>
    (totalDegree_mul _ _).trans (add_le_add (six j (fun i => e i j)) (six j l))).trans_eq (by decide : (∑ _ : Side,(6+6))=72))))

def options : Node → Type
  | .inl _ => Fin 7
  | .inr _ => Fin 13

instance (v : Node) : Fintype (options v) := by cases v <;> exact inferInstanceAs (Fintype (Fin _))

def point : ∀ i, options i → ℤ
  | .inl _, z => z.val
  | .inr _, z => z.val

def wtCore : Core → Color → ℤ
  | .inl _ => leftWeight
  | .inr _ => edgeWeight

def weightAt : ∀ i, options i → ℤ
  | .inl v => wtCore v
  | .inr j => rightWeight j

def leading : Node → ℤ
  | .inl (.inl _) => 120
  | .inl (.inr _) => 720
  | .inr _ => scale

theorem moments (v : Node) {k : ℕ} (h : k≤target v) :
    (∑ z, weightAt v z * point v z ^ k) = if k=target v then leading v else 0 := by
  rw [target_apply] at h ⊢
  rcases v with (i|u)|j
  · exact left_moment k h
  · exact edge_moment k h
  · exact right_moment j k h

def assignments : (Grid × (Side → Fin 13)) ≃ (∀ i, options i) where
  toFun p := fun i => Sum.rec (motive := fun i => options i) p.1 p.2 i
  invFun q := (fun u => q (.inl u),fun j => q (.inr j))
  left_inv _ := rfl
  right_inv q := funext (fun i => by cases i <;> rfl)

def rowV (c : Grid) (i : Side) : ℤ := vand (fun j => ((row c i j).val : ℤ))
def colV (c : Grid) (j : Side) : ℤ := vand (fun i => ((edge c i j).val : ℤ))
def score (c : Grid) : ℤ := (∏ i, leftWeight (left c i)) * (∏ i, ∏ j, edgeWeight (edge c i j)) *
  ((∏ i, rowV c i) * ∏ j, colV c j) * ∏ j, column j (left c) (fun i => edge c i j)

theorem at_row (x : Node → ℤ) (i : Side) :
    eval x (vand (Fin.cons (X (l i)) (fun j => X (e i j)))) = vand (Fin.cons (x (l i)) (fun j => x (e i j))) := by
  have eq : (fun t : Fin 7 => eval x ((Fin.cons (X (l i)) (fun j => X (e i j)) : Fin 7 → MvPolynomial Node ℤ) t)) =
      Fin.cons (x (l i)) (fun j => x (e i j)) := by
    funext t; exact Fin.cases (by simp) (fun _ => by simp) t
  rw [←eq]; simp [vand]

theorem eval_pair (c : Grid) (y : Side → Fin 13) :
    eval (fun v => point v (assignments (c,y) v)) polynomial =
      ((∏ i, rowV c i) * ∏ j, colV c j) *
      ∏ j, ((∏ i, (((y j).val : ℤ)-(edge c i j).val)) * ∏ i, (((y j).val : ℤ)-(left c i).val)) := by
  simp only [polynomial,corePoly,map_mul,map_prod,at_row,map_sub,eval_X]
  congr 2
  apply prod_congr rfl
  intro j _
  simp [colV,vand,assignments,point,e,edge]

theorem grid_extraction : (∑ c : Grid, score c) = polynomial.coeff target * ∏ v, leading v := by
  have ex := BKWTensorDifference.coefficient point weightAt leading target (fun i _ h => moments i h) polynomial (target_sum ▸ degree_bound)
  rw [←ex,←assignments.sum_comp (fun a => (∏ v, weightAt v (a v)) * eval (fun v => point v (a v)) polynomial),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  let C (j : Side) (z : Fin 13) := (∏ i : Side, ((z.val : ℤ)-(edge c i j).val)) * ∏ i : Side, ((z.val : ℤ)-(left c i).val)
  have colsum (j : Side) : column j (left c) (fun i => edge c i j) = ∑ z, rightWeight j z * C j z := by
    simp [C,column,mul_assoc]
  simp only [score,colsum,Fintype.prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  have weights : (∏ v, weightAt v (assignments (c,y) v)) =
      ((∏ i, leftWeight (left c i)) * ∏ i, ∏ j, edgeWeight (edge c i j)) * ∏ j, rightWeight j (y j) := by
    rw [Fintype.prod_sum_type]
    change ((∏ v : Core, wtCore v (c v)) * ∏ j, rightWeight j (y j)) = _
    rw [Fintype.prod_sum_type]
    change (((∏ i, leftWeight (left c i)) * ∏ u : Side × Side, edgeWeight (edge c u.1 u.2)) * _) = _
    rw [Fintype.prod_prod_type]
  rw [weights,eval_pair,Finset.prod_mul_distrib (f:=fun j => rightWeight j (y j)) (g:=fun j => C j (y j))]
  change _ = _
  dsimp only [C]
  ring

end MathPapers.Combinatorics.BKWSquareSixPolynomial
