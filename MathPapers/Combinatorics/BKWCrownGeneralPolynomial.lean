import MathPapers.Combinatorics.BKWCrownGeneralGrid
import MathPapers.Combinatorics.BKWCrownGeneralMoment
import Mathlib.LinearAlgebra.Vandermonde

/-! Two stars per diagonal index, with all off-diagonal vertex conflicts. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralPolynomial

open Finset MvPolynomial BKWCrownTransport BKWCrownGeneralGrid

open BKWCrownGeneralMoment

variable {n : ℕ}

def vand {R : Type*} [CommRing R] (x : (Fin (n+1)) → R) : R :=
  ∏ i, ∏ j ∈ Ioi i, (x j-x i)

def cross {R : Type*} [CommRing R] (c : (Cell n) → R) : R :=
  ∏ i : (Fin (n+1)), ∏ j : (Fin (n+1)), if i=j then 1 else c (right j)-c (left i)

def formula {R : Type*} [CommRing R] (c : (Cell n) → R) : R :=
  ((∏ i : (Fin (n+1)), vand (fun j => c (entry i j))) * ∏ j : (Fin (n+1)), vand (fun i => c (column j i))) * cross c

noncomputable def poly (n : ℕ) : MvPolynomial (Cell n) ℤ := formula X

theorem eval_poly (x : (Cell n) → ℤ) : eval x (poly n) = formula x := by
  classical
  simp [poly,formula,vand,cross,apply_ite (eval x)]

theorem vand_ne_zero {x : (Fin (n+1)) → ℤ} : vand x ≠ 0 ↔ Function.Injective x := by
  rw [vand,←Matrix.det_vandermonde,Matrix.det_vandermonde_ne_zero_iff]

theorem formula_ne_zero {x : (Cell n) → ℤ} : formula x ≠ 0 ↔ Good x := by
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

noncomputable def target (n : ℕ) : (Cell n) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

theorem target_apply (v : (Cell n)) : target n v = n := rfl

def pairs (n : ℕ) : ℕ := ∑ i : Fin (n+1), ∑ _j ∈ Ioi i, 1

theorem neighbours (i : Fin (n+1)) :
    (∑ j : Fin (n+1), if i = j then 0 else 1 : ℕ) = n := by
  simp only [show ∀ j : Fin (n+1), (if i=j then 0 else 1 : ℕ) = if ¬ i=j then 1 else 0 from fun j => by simp]
  rw [← sum_filter]
  rw [show (univ.filter fun j => ¬i = j) = univ.erase i by ext j; simp [eq_comm]]
  simp

theorem double_pairs (n : ℕ) : pairs n + pairs n = (n+1)*n := by
  have pair_eq : pairs n = ∑ i : Fin (n+1), ∑ j : Fin (n+1), if i < j then 1 else 0 := by
    unfold pairs
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    congr 1
    ext j
    simp
  rw [pair_eq]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  calc
    _ = ∑ i : Fin (n+1), ∑ j : Fin (n+1), if i = j then 0 else 1 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h|h|h
      · simp [h, h.ne, not_lt_of_ge h.le]
      · simp [h]
      · simp [h, h.ne', not_lt_of_ge h.le]
    _ = _ := by simp [neighbours]

theorem target_sum (n : ℕ) :
    (∑ v, target n v) = ((n+1) + (n+1)*(n+1))*n := by simp [target_apply]

theorem degree_bound (n : ℕ) : (poly n).totalDegree ≤ ∑ v, target n v := by
  classical
  have one (u v : Cell n) : ((X u-X v : MvPolynomial (Cell n) ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have star (v : Fin (n+1) → Cell n) :
      (vand (fun i => (X (v i) : MvPolynomial (Cell n) ℤ))).totalDegree ≤ pairs n :=
    (totalDegree_finset_prod _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_finset_prod _ _).trans (sum_le_sum fun j _ => one (v j) (v i)))
  have links (i : Fin (n+1)) : (∏ j : Fin (n+1), if i=j then 1 else
      (X (right j)-X (left i) : MvPolynomial (Cell n) ℤ)).totalDegree ≤ n := by
    apply (totalDegree_finset_prod _ _).trans
    apply le_trans _ (neighbours i).le
    apply sum_le_sum
    intro j _
    split_ifs
    · simp
    · exact one _ _
  have stars (f : Fin (n+1) → Fin (n+1) → Cell n) :
      (∏ i, vand (fun j => (X (f i j) : MvPolynomial (Cell n) ℤ))).totalDegree ≤ (n+1)*pairs n :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun i _ => star (f i))).trans_eq (by simp))
  have side : (cross (X : Cell n → MvPolynomial (Cell n) ℤ)).totalDegree ≤ (n+1)*n :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun i _ => links i)).trans_eq (by simp))
  apply (totalDegree_mul _ _).trans
  apply (add_le_add ((totalDegree_mul _ _).trans (add_le_add (stars entry) (stars column))) side).trans
  rw [← mul_add, double_pairs, target_sum]
  exact le_of_eq (by ring)

def point (c : Coloring n) (v : Cell n) : ℤ := natural (c v)

noncomputable def masses (c : Coloring n) : ℤ := ∏ v, weight (c v)

noncomputable def score (c : Coloring n) : ℤ := masses c * formula (point c)

theorem point_good (c : Coloring n) : Good (point c) ↔ Good c := by
  have h {u v : Cell n} : point c u = point c v ↔ c u = c v := natural_injective.eq_iff
  simp only [Good,Function.Injective,h,ne_eq]

theorem unused (c : Coloring n) (bad : ¬Good c) : score c = 0 := by
  have h : ¬Good (point c) := by simpa only [point_good] using bad
  rw [score,not_ne_iff.mp (fun hn => h (formula_ne_zero.mp hn)),mul_zero]

theorem extract (n : ℕ) :
    (∑ c : Coloring n, score c) = (poly n).coeff (target n) * ∏ _v : Cell n, lead n := by
  have d := BKWTensorDifference.coefficient (J := fun _ : Cell n => Fin (n+1))
    (fun _ => natural) (fun _ => weight) (fun _ => lead n) (target n)
    (fun _ k hk => moment k hk) (poly n) (degree_bound n)
  simpa only [score,masses,point,eval_poly] using d

end MathPapers.Combinatorics.BKWCrownGeneralPolynomial
