import MathPapers.Combinatorics.BKWSquareSixWeights
import MathPapers.Combinatorics.BKWFourMissing
import Mathlib.Algebra.Polynomial.BigOperators

/-! Right-vertex moments force distinct left labels and the prescribed
omission in every column. -/
namespace MathPapers.Combinatorics.BKWSquareSixColumns

open Finset Polynomial BKWSquareSixWeights
open scoped BigOperators

def column (j : Fin 6) (a e : Fin 6 → Fin 7) : ℤ :=
  ∑ z : Fin 13, rightWeight j z * (∏ i, ((z.val : ℤ) - (e i).val)) *
    ∏ i, ((z.val : ℤ) - (a i).val)

theorem column_value (j : Fin 6) (a e : Fin 6 → Fin 7) (k : Fin 6)
    (inject : Function.Injective e) (missing : ∀ i, e i ≠ a k) :
    column j a e = scale * ∏ l : Fin 5, ((j.val : ℤ) - (a (k.succAbove l)).val) := by
  let full : Fin 7 → Fin 7 := Fin.cons (a k) e
  have perm : Function.Bijective full := Finite.injective_iff_bijective.mp
    (Fin.cons_injective_of_injective (fun ⟨i,hi⟩ => missing i hi) inject)
  have factor (z : ℤ) : (z-(a k).val)*(∏ i, (z-(e i).val)) = base z := by
    have H := (Equiv.ofBijective full perm).prod_comp (fun i => z - i.val)
    change (∏ i, (z - ((Equiv.ofBijective full perm) i).val)) = base z at H
    simpa [Fin.prod_univ_succ,full] using H
  have pull (z : Fin 13) :
      rightWeight j z * (∏ i, ((z.val : ℤ)-(e i).val)) * (∏ i, ((z.val : ℤ)-(a i).val)) =
      rightWeight j z * base z.val * ∏ l : Fin 5, ((z.val : ℤ)-(a (k.succAbove l)).val) := by
    rw [Fin.prod_univ_succAbove (fun i => (z.val : ℤ)-(a i).val) k,←factor]
    ring
  rw [column,Finset.sum_congr rfl (fun z _ => pull z)]
  let Q : ℤ[X] := ∏ l : Fin 5, (Polynomial.X - Polynomial.C ((a (k.succAbove l)).val : ℤ))
  have low : Q.natDegree ≤ 5 := (Polynomial.natDegree_prod_le _ _).trans (by simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one]; decide)
  simpa [Q,Polynomial.eval_prod] using divided_eval j Q low

def Forced (a : Fin 6 → Fin 7) (e : Fin 6 → Fin 6 → Fin 7) : Prop :=
  Function.Injective a ∧ ∀ i j, e i j ≠ j.castSucc

instance (a : Fin 6 → Fin 7) (e : Fin 6 → Fin 6 → Fin 7) : Decidable (Forced a e) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem forced_of_nonzero (a : Fin 6 → Fin 7) (e : Fin 6 → Fin 6 → Fin 7)
    (low : ∀ i, (a i).val < 6)
    (rows : ∀ i, Function.Surjective (Fin.cons (a i) (e i)))
    (cols : ∀ j, Function.Injective (fun i => e i j))
    (nz : ∀ j, column j a (fun i => e i j) ≠ 0) : Forced a e := by
  choose k miss using fun j => BKWFourMissing.missing_in_row a e rows cols j
  let f (i : Fin 6) : Fin 6 := ⟨(a i).val,low i⟩
  have unique (j i) (same : f i = j) : i = k j := by
    by_contra ne
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq ne
    have eq : (a i).val = j.val := congrArg Fin.val same
    apply nz j
    rw [column_value j a _ (k j) (cols j) (miss j),
      prod_eq_zero (mem_univ l) (by rw [hl,eq]; simp),mul_zero]
  have inj : Function.Injective f := by
    intro i l eq
    exact (unique (f l) i eq).trans (unique (f l) l rfl).symm
  refine ⟨fun i l eq => inj (Fin.ext (congrArg (fun t : Fin 7 => t.val) eq)),?_⟩
  intro i j
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj j
  have hk := unique j u hu
  have val : (a u).val = j.val := congrArg Fin.val hu
  have cast : a (k j) = j.castSucc := by rw [←hk]; exact Fin.ext val
  exact cast ▸ miss j i

def unit (j : Fin 6) : ℤ := ∏ x ∈ univ.erase j, ((j.val : ℤ)-x.val)

theorem erased_product (j k : Fin 6) (a : Fin 6 → Fin 7)
    (low : ∀ i, (a i).val < 6) (inj : Function.Injective a) (hit : a k = j.castSucc) :
    (∏ l : Fin 5, ((j.val : ℤ)-(a (k.succAbove l)).val)) = unit j := by
  let f (l : Fin 5) : Fin 6 := ⟨(a (k.succAbove l)).val,low _⟩
  have fi : Function.Injective f := by
    intro u v eq; exact Fin.succAbove_right_injective (p := k) (inj (Fin.ext (congrArg (fun t : Fin 6 => t.val) eq)))
  have im : univ.image f = univ.erase j := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hx
      refine mem_erase.mpr ⟨fun eq => ?_,mem_univ _⟩
      apply Fin.succAbove_ne k l
      apply inj
      rw [hit]
      exact Fin.ext (congrArg (fun t : Fin 6 => t.val) eq)
    · rw [card_image_of_injective _ fi]
      simp
  have eq := prod_image (f := fun x : Fin 6 => (j.val : ℤ)-x.val) (s := univ) (g := f) fi.injOn
  rw [im] at eq
  exact eq.symm.trans rfl

theorem forced_column (j : Fin 6) (a : Fin 6 → Fin 7) (e : Fin 6 → Fin 6 → Fin 7)
    (low : ∀ i, (a i).val < 6) (h : Forced a e) (cols : ∀ j, Function.Injective (fun i => e i j)) :
    column j a (fun i => e i j) = scale * unit j := by
  let f (i : Fin 6) : Fin 6 := ⟨(a i).val,low i⟩
  have inj : Function.Injective f := fun i k eq => h.1 (Fin.ext (congrArg (fun t : Fin 6 => t.val) eq))
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj j
  have hit : a k = j.castSucc := Fin.ext (congrArg (fun t : Fin 6 => t.val) hk)
  rw [column_value j a _ k (cols j) (fun u => hit.symm ▸ h.2 u j),erased_product j k a low h.1 hit]

end MathPapers.Combinatorics.BKWSquareSixColumns
