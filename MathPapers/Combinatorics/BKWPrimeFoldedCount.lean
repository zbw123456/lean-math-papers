import MathPapers.Combinatorics.BKWPrimeFoldedRanks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Count the admissible rows by fixing two prescribed images. The chosen
images can be any distinct values, including either of the first two labels. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedCount

open Equiv Finset BKWPrimeFoldedRanks

local instance {n : ℕ} (q : P n) : Decidable (good q) :=
  inferInstanceAs (Decidable ((q 0).val=n+1 ∧ (q 1).val=n))

theorem split_perm {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Perm (Fin (n+1)) → A) :
    ∑ p, f p = ∑ a : Fin (n+1), ∑ q : Perm (Fin n), f (Perm.decomposeFin.symm (a,q)) := by
  rw [←Equiv.sum_comp Perm.decomposeFin.symm f,Fintype.sum_prod_type]

theorem one_image {n : ℕ} (v : Fin (n+1)) :
    (∑ q : Perm (Fin (n+1)), if q 0=v then 1 else 0 : ℕ) = n.factorial := by
  rw [split_perm n]
  simp [Fintype.card_perm]

theorem two_images {n : ℕ} (u v : Fin (n+2)) (ne : u≠v) :
    (∑ q : P n, if q 0=u ∧ q 1=v then 1 else 0 : ℕ) = n.factorial := by
  classical
  rw [split_perm (n+1), Finset.sum_eq_single u]
  · have swapped : swap 0 u v ≠ 0 := by
      intro eq
      have h := (swap 0 u).injective (eq.trans (swap_apply_right 0 u).symm)
      exact ne h.symm
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero swapped
    have reduce (e : Perm (Fin (n+1))) :
        Perm.decomposeFin.symm (u,e) 0=u ∧ Perm.decomposeFin.symm (u,e) 1=v ↔ e 0=j := by
      simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_one,true_and]
      constructor
      · intro h
        have eq := congrArg (swap 0 u) h
        rw [swap_apply_self,←hj] at eq
        exact Fin.succ_inj.mp eq
      · intro h
        rw [h,hj,swap_apply_self]
    simp only [reduce,one_image]
  · intro a _ ha
    simp [ha]
  · simp

theorem count_rows (n : ℕ) : (∑ q : P n, if good q then (1:ℕ) else 0) = n.factorial := by
  have two := two_images (Fin.last (n+1)) (Fin.last n).castSucc (by
    intro eq
    have e := congrArg Fin.val eq
    change n+1=n at e
    omega)
  simpa only [good,←Fin.val_inj,Fin.val_last,Fin.coe_castSucc] using two

end MathPapers.Combinatorics.BKWPrimeFoldedCount
