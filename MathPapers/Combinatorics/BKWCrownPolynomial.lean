import MathPapers.Combinatorics.BKWCrownGrid
import MathPapers.Combinatorics.BKWGridDifference
import Mathlib.LinearAlgebra.Vandermonde

/-! The ten stars of the five-crown and its twenty vertex-vertex conflicts. -/
namespace MathPapers.Combinatorics.BKWCrownPolynomial

open Finset MvPolynomial BKWCrownLatin BKWCrownGrid

def vand {R : Type*} [CommRing R] (x : I → R) : R :=
  ∏ i, ∏ j ∈ Ioi i, (x j-x i)

def cross {R : Type*} [CommRing R] (c : Cell → R) : R :=
  ∏ i : I, ∏ j : I, if i=j then 1 else c (right j)-c (left i)

def formula {R : Type*} [CommRing R] (c : Cell → R) : R :=
  ((∏ i : I, vand (fun j => c (entry i j))) * ∏ j : I, vand (fun i => c (column j i))) * cross c

noncomputable def poly : MvPolynomial Cell ℤ := formula X

theorem eval_poly (x : Cell → ℤ) : eval x poly = formula x := by
  classical
  simp [poly,formula,vand,cross,apply_ite (eval x)]

theorem vand_ne_zero {x : I → ℤ} : vand x ≠ 0 ↔ Function.Injective x := by
  rw [vand,←Matrix.det_vandermonde,Matrix.det_vandermonde_ne_zero_iff]

theorem formula_ne_zero {x : Cell → ℤ} : formula x ≠ 0 ↔ Good x := by
  unfold formula cross Good
  simp only [mul_ne_zero_iff,prod_ne_zero_iff,mem_univ,true_implies,vand_ne_zero]
  constructor
  · rintro ⟨⟨rows,cols⟩,sides⟩
    refine ⟨rows,cols,fun i j ne => ?_⟩
    exact (sub_ne_zero.mp (by simpa only [if_neg ne] using sides i j)).symm
  · rintro ⟨rows,cols,sides⟩
    refine ⟨⟨rows,cols⟩,fun i j => ?_⟩
    by_cases ne : i=j
    · simp [ne]
    · simpa only [if_neg ne] using sub_ne_zero.mpr (sides i j ne).symm

noncomputable def target : Cell →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 4)

theorem target_apply (v : Cell) : target v = 4 := rfl

theorem target_sum : ∑ v, target v = 120 := by simp [target_apply]

theorem degree_bound : poly.totalDegree ≤ 120 := by
  classical
  have one (u v : Cell) : ((X u-X v : MvPolynomial Cell ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have star (v : I → Cell) : (vand (fun i => (X (v i) : MvPolynomial Cell ℤ))).totalDegree ≤ 10 := by
    apply (totalDegree_finset_prod _ _).trans
    calc _ ≤ ∑ i : I, ∑ _j ∈ Ioi i, 1 := sum_le_sum fun i _ =>
               (totalDegree_finset_prod _ _).trans (sum_le_sum fun j _ => one (v j) (v i))
         _ = _ := by decide
  have links (i : I) : (∏ j : I, if i=j then 1 else (X (right j)-X (left i) : MvPolynomial Cell ℤ)).totalDegree ≤ 4 := by
    apply (totalDegree_finset_prod _ _).trans
    calc _ ≤ ∑ j : I, if i=j then 0 else 1 := sum_le_sum fun j _ => by
                split_ifs with h
                · simp
                · exact one _ _
         _ = 4 := (by decide : ∀ i : I, (∑ j : I, if i=j then 0 else 1 : ℕ) = 4) i
  have stars (f : I → I → Cell) : (∏ i, vand (fun j => (X (f i j) : MvPolynomial Cell ℤ))).totalDegree ≤ 50 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun i _ => star (f i))).trans_eq (by decide))
  exact (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (stars entry) (stars column)))
    ((totalDegree_finset_prod _ _).trans ((sum_le_sum (fun i _ => links i)).trans_eq (by decide : (∑ _i : I, (4 : ℕ)) = 20))))

def point (c : Coloring) (v : Cell) : ℤ := (c v).val

def masses (c : Coloring) : ℤ := ∏ v, BKWGridDifference.weight 4 (c v)

def score (c : Coloring) : ℤ := masses c * formula (point c)

theorem point_good (c : Coloring) : Good (point c) ↔ Good c := by
  have h {u v : Cell} : point c u = point c v ↔ c u = c v := by simp [point,Fin.ext_iff]
  simp only [Good,Function.Injective,h,ne_eq]

theorem unused (c : Coloring) (bad : ¬Good c) : score c = 0 := by
  have h : ¬Good (point c) := by simpa only [point_good] using bad
  rw [score,not_ne_iff.mp (fun hn => h (formula_ne_zero.mp hn)),mul_zero]

theorem extract : (∑ c : Coloring, score c) = poly.coeff target * 24^30 := by
  have d := BKWGridDifference.coefficient target (fun v => Or.inr (Or.inr (target_apply v))) poly
    (target_sum ▸ degree_bound : poly.totalDegree ≤ ∑ v, target v)
  simpa only [target_apply,score,masses,point,eval_poly,prod_const,card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using d

end MathPapers.Combinatorics.BKWCrownPolynomial
