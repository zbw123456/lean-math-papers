import MathPapers.Combinatorics.BKWTensorDifference

/-! Integer interpolation for a column of the total graph of K₄,₄.
The weights select the value at j of a cubic quotient by
X(X−1)(X−2)(X−3)(X−4), and have zero moments below degree five. -/
namespace MathPapers.Combinatorics.BKWFourWeights

open Finset
open scoped BigOperators

def weight : Fin 4 → Fin 9 → ℤ :=
  ![![-533,3360,-9240,14560,-14490,9408,-3920,960,-105],
    ![-420,2552,-6720,10080,-9520,5880,-2352,560,-60],
    ![-330,1920,-4788,6720,-5880,3360,-1260,288,-30],
    ![-260,1440,-3360,4312,-3360,1680,-560,120,-12]]

def base (z : ℤ) := z*(z-1)*(z-2)*(z-3)*(z-4)

theorem moments (j : Fin 4) {d : ℕ} (h : d ≤ 5) :
    (∑ z : Fin 9, weight j z * (z.val : ℤ)^d) = if d=5 then 20160 else 0 := by
  let k : Fin 6 := ⟨d,Nat.lt_succ_of_le h⟩
  exact (by decide : ∀ (i : Fin 4) (q : Fin 6), (∑ z : Fin 9, weight i z * (z.val : ℤ)^q.val) =
    if q.val=5 then 20160 else 0) j k

theorem quotient_moments (j : Fin 4) (q : Fin 4) :
    (∑ z : Fin 9, weight j z * base z.val * (z.val : ℤ)^q.val) = 20160 * (j.val : ℤ)^q.val := by
  exact (by decide : ∀ (i k : Fin 4), (∑ z : Fin 9, weight i z * base z.val * (z.val : ℤ)^k.val) =
    20160 * (i.val : ℤ)^k.val) j q

theorem cubic_quotient (j : Fin 4) (a b c : ℤ) :
    (∑ z : Fin 9, weight j z * base z.val * (z.val-a)*(z.val-b)*(z.val-c)) =
      20160 * (j.val-a)*(j.val-b)*(j.val-c) := by
  have expand (z : Fin 9) :
      weight j z * base z.val * (z.val-a)*(z.val-b)*(z.val-c) =
      weight j z * base z.val * (z.val : ℤ)^3 -
      (a+b+c)*(weight j z * base z.val * (z.val : ℤ)^2) +
      (a*b+a*c+b*c)*(weight j z * base z.val * (z.val : ℤ)^1) -
      a*b*c*(weight j z * base z.val * (z.val : ℤ)^0) := by ring
  rw [sum_congr rfl (fun z _ => expand z),sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  have h0 := quotient_moments j 0
  have h1 := quotient_moments j 1
  have h2 := quotient_moments j 2
  have h3 := quotient_moments j 3
  rw [show (3 : Fin 4).val = (3 : ℕ) by decide] at h3
  norm_num at h0 h1 h2 h3 ⊢
  linear_combination h3 - (a+b+c)*h2 + (a*b+a*c+b*c)*h1 - a*b*c*h0

def column (j : Fin 4) (a e : Fin 4 → Fin 5) : ℤ :=
  ∑ z : Fin 9, weight j z * (∏ i, ((z.val : ℤ) - (e i).val)) *
    ∏ i, ((z.val : ℤ) - (a i).val)

theorem product_five (z : ℤ) : (∏ i : Fin 5, (z-i.val)) = base z := by
  simp [Fin.prod_univ_succ,base]; ring

theorem column_value (j : Fin 4) (a e : Fin 4 → Fin 5) (k : Fin 4)
    (inject : Function.Injective e) (missing : ∀ i, e i ≠ a k) :
    column j a e = 20160 * ∏ l : Fin 3, ((j.val : ℤ) - (a (k.succAbove l)).val) := by
  let full : Fin 5 → Fin 5 := Fin.cons (a k) e
  have perm : Function.Bijective full := Finite.injective_iff_bijective.mp
    (Fin.cons_injective_of_injective (fun ⟨i,hi⟩ => missing i hi) inject)
  have factor (z : ℤ) : (z-(a k).val)*(∏ i, (z-(e i).val)) = base z := by
    have H := (Equiv.ofBijective full perm).prod_comp (fun i => z - i.val)
    rw [product_five] at H
    simpa [Fin.prod_univ_succ,full] using H
  have pull (z : Fin 9) :
      weight j z * (∏ i, ((z.val : ℤ)-(e i).val)) * (∏ i, ((z.val : ℤ)-(a i).val)) =
      weight j z * base z.val * ∏ l : Fin 3, ((z.val : ℤ)-(a (k.succAbove l)).val) := by
    rw [Fin.prod_univ_succAbove (fun i => (z.val : ℤ)-(a i).val) k,←factor]
    ring
  rw [column,Finset.sum_congr rfl (fun z _ => pull z)]
  simpa [Fin.prod_univ_succ,mul_assoc] using
    cubic_quotient j (a (k.succAbove 0)).val (a (k.succAbove 1)).val (a (k.succAbove 2)).val

end MathPapers.Combinatorics.BKWFourWeights
