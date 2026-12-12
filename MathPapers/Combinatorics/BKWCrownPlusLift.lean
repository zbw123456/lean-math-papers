import MathPapers.Combinatorics.BKWCrownPlusFill

/-! Prolong a translation-invariant square along any nonzero parallel diagonal.
The new boundary row and column are translations. -/
namespace MathPapers.Combinatorics.BKWCrownPlusLift

open Equiv Finset BKWCrownPlusAction
open BKWCrownPlusFill (Offset)
open BKWCrownFunction (Complete)
open BKWCrownDiagonal (extend)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def entry (u : Complete p) (a : Offset p) : Point p → Point p → Point p
  | none, none => none
  | some i, none => some (i + u.val a.val)
  | none, some j => some (j + (u.val a.val - a.val))
  | some i, some j => if j-i = a.val then none else some (i + u.val (j-i))

noncomputable def liftPerm (e : Perm (ZMod p)) (i : ZMod p) : Perm (Point p) :=
  (swap none (some i)).trans e.optionCongr

theorem row_eq (u : Complete p) (a : Offset p) (i : ZMod p) :
    entry u a (some i) = (liftPerm (BKWCrownExcess.row (extend u) i) (i+a.val) : Point p → Point p) := by
  funext y
  cases y with
  | none =>
    change some (i + u.val a.val) = some (i + u.val (i+a.val-i))
    rw [add_sub_cancel_left]
  | some j =>
    have eq : j-i = a.val ↔ j=i+a.val := sub_eq_iff_eq_add'
    simp only [entry,liftPerm,Equiv.trans_apply,swap_apply_def,Option.some.injEq,
      reduceCtorEq,if_false,eq]
    split <;> rfl

theorem col_eq (u : Complete p) (a : Offset p) (j : ZMod p) :
    (fun x => entry u a x (some j)) =
      (liftPerm (BKWCrownExcess.column (extend u) j) (j-a.val) : Point p → Point p) := by
  funext x
  cases x with
  | none =>
    change some (j + (u.val a.val - a.val)) = some (j-a.val + u.val (j-(j-a.val)))
    rw [sub_sub_cancel]
    congr 1
    abel
  | some i =>
    have eq : j-i = a.val ↔ i=j-a.val := by
      rw [sub_eq_iff_eq_add',eq_sub_iff_add_eq,eq_comm]
    simp only [entry,liftPerm,Equiv.trans_apply,swap_apply_def,Option.some.injEq,
      reduceCtorEq,if_false,eq]
    split <;> rfl

theorem last_row (u : Complete p) (a : Offset p) :
    entry u a none = (shift (u.val a.val-a.val) : Point p → Point p) := by
  funext x
  cases x <;> rfl

theorem last_col (u : Complete p) (a : Offset p) :
    (fun x => entry u a x none) = (shift (u.val a.val) : Point p → Point p) := by
  funext x
  cases x <;> rfl

def square (u : Complete p) (a : Offset p) : Square p := by
  refine ⟨entry u a,?_,?_,?_⟩
  · rintro (_|i)
    · rw [last_row]
      exact Equiv.bijective _
    · rw [row_eq]
      exact Equiv.bijective _
  · rintro (_|j)
    · rw [last_col]
      exact Equiv.bijective _
    · rw [col_eq]
      exact Equiv.bijective _
  · rintro (_|i)
    · rfl
    · simp [entry,a.property.symm,u.property.1]

def lift (u : Complete p) (a : Offset p) : Fixed p := by
  refine ⟨square u a,fixed_of _ ?_⟩
  intro t x y
  change entry u a (shift t x) (shift t y) = shift t (entry u a x y)
  cases x <;> cases y <;> simp [shift,entry,add_sub_add_right_eq_sub,add_right_comm]
  split <;> simp [add_right_comm]

theorem liftPerm_sign (e : Perm (ZMod p)) (i : ZMod p) :
    (liftPerm e i).sign = e.sign * (-1) := by
  rw [liftPerm,Perm.sign_trans,Equiv.optionCongr_sign,Perm.sign_swap (by simp)]

theorem shift_sign (odd : 2 < p) (t : ZMod p) : (shift t).sign = 1 := by
  rw [shift,Equiv.optionCongr_sign,BKWCrownFixed.even_translation odd]

theorem parity_lift (odd : 2 < p) (u : Complete p) (a : Offset p) :
    parity (lift u a).val = BKWCrownFixed.weight u := by
  have r (i : ZMod p) : row (lift u a).val (some i) =
      liftPerm (BKWCrownExcess.row (extend u) i) (i+a.val) :=
    Equiv.ext (congrFun (row_eq u a i))
  have c (j : ZMod p) : col (lift u a).val (some j) =
      liftPerm (BKWCrownExcess.column (extend u) j) (j-a.val) :=
    Equiv.ext (congrFun (col_eq u a j))
  have r0 : row (lift u a).val none = shift (u.val a.val-a.val) :=
    Equiv.ext (congrFun (last_row u a))
  have c0 : col (lift u a).val none = shift (u.val a.val) :=
    Equiv.ext (congrFun (last_col u a))
  rw [←BKWCrownExcess.extend_weight odd]
  simp only [parity,BKWCrownExcess.parity,Fintype.prod_option,r,c,r0,c0,shift_sign odd,
    one_mul,liftPerm_sign,prod_mul_distrib]
  rw [mul_mul_mul_comm,Int.units_mul_self,mul_one]

end MathPapers.Combinatorics.BKWCrownPlusLift
