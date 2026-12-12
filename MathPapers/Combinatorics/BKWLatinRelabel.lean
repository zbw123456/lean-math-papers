import MathPapers.Combinatorics.BKWLatinSign

/-! Simultaneous relabelling of the rows, columns and symbols of a reduced
Latin square preserves its row-column sign. -/
namespace MathPapers.Combinatorics.BKWLatinRelabel

open Finset Equiv BKWLatinBorder BKWLatinSign
open scoped BigOperators

variable {n : ℕ}

def relabel (s : Fix n) (r : Reduced n) : Reduced n :=
  ⟨⟨⟨fun i j => s.val (r.val.val.val (s.val.symm i) (s.val.symm j)),
       fun i => s.val.bijective.comp ((r.val.val.property.1 _).comp s.val.symm.bijective),
       fun j => s.val.bijective.comp ((r.val.val.property.2 _).comp s.val.symm.bijective)⟩,
     fun j => by change s.val (r.val.val.val (s.val.symm 0) (s.val.symm j)) = j; rw [show s.val.symm 0=0 from (inverse s).property,r.val.property,Equiv.apply_symm_apply]⟩,
   fun i => by change s.val (r.val.val.val (s.val.symm i) (s.val.symm 0)) = i; rw [show s.val.symm 0=0 from (inverse s).property,r.property,Equiv.apply_symm_apply]⟩

theorem relabel_inv (s : Fix n) (r : Reduced n) : relabel (inverse s) (relabel s r) = r := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i j
  change s.val.symm (s.val (r.val.val.val (s.val.symm (s.val i)) (s.val.symm (s.val j)))) = _
  simp

def iso (s : Fix n) : Reduced n ≃ Reduced n where
  toFun := relabel s
  invFun := relabel (inverse s)
  left_inv := relabel_inv s
  right_inv := relabel_inv (inverse s)

def conjugate (s q : Perm (I n)) : Perm (I n) := (s.symm.trans q).trans s

theorem row_relabel (s : Fix n) (r : Reduced n) (i : I n) :
    rowPerm (relabel s r).val.val i = conjugate s.val (rowPerm r.val.val (s.val.symm i)) := Equiv.ext fun _ => rfl

theorem col_relabel (s : Fix n) (r : Reduced n) (j : I n) :
    colPerm (relabel s r).val.val j = conjugate s.val (colPerm r.val.val (s.val.symm j)) := Equiv.ext fun _ => rfl

theorem conjugate_sign (s q : Perm (I n)) : (conjugate s q).sign = q.sign := by
  simp only [conjugate,Equiv.Perm.sign_trans,Equiv.Perm.sign_symm]
  calc
    _ = s.sign*s.sign*q.sign := by ac_rfl
    _ = _ := by rw [Int.units_mul_self,one_mul]

theorem relabel_sign (s : Fix n) (r : Reduced n) : sign (relabel s r).val.val = sign r.val.val := by
  unfold sign
  simp only [row_relabel,col_relabel,conjugate_sign]
  rw [Equiv.prod_comp s.val.symm (fun i => (rowPerm r.val.val i).sign),
    Equiv.prod_comp s.val.symm (fun j => (colPerm r.val.val j).sign)]

abbrev Fiber (q : Perm (Fin 7)) := {r : Reduced 6 // rowPerm r.val.val 1 = q}

noncomputable def fiberSum (q : Perm (Fin 7)) : ℤ := ∑ r : Fiber q, (sign r.val.val.val : ℤ)

theorem conjugate_inverse (s q : Perm (I n)) : conjugate s.symm (conjugate s q) = q := by
  apply Equiv.ext
  intro i
  simp [conjugate]

noncomputable def fiberIso (s : Fix 6) (one : s.val 1=1) (q : Perm (Fin 7)) : Fiber q ≃ Fiber (conjugate s.val q) where
  toFun r := ⟨relabel s r.val,by rw [row_relabel,s.val.symm_apply_eq.mpr one.symm,r.property]⟩
  invFun r := ⟨relabel (inverse s) r.val,by
    rw [row_relabel]
    change conjugate s.val.symm (rowPerm r.val.val.val (s.val 1)) = q
    rw [one,r.property,conjugate_inverse]⟩
  left_inv r := Subtype.ext (relabel_inv s r.val)
  right_inv r := Subtype.ext (relabel_inv (inverse s) r.val)

theorem conjugate_sum (s : Fix 6) (one : s.val 1=1) (q : Perm (Fin 7)) : fiberSum q = fiberSum (conjugate s.val q) := by
  unfold fiberSum
  rw [←Equiv.sum_comp (fiberIso s one q)]
  apply sum_congr rfl
  intro r _
  exact congrArg Units.val (relabel_sign s r.val).symm

end MathPapers.Combinatorics.BKWLatinRelabel
