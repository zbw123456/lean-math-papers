import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators

/-! Completing the missing first column gives a Latin square whose first row
is normalized. Reordering its rows restores the first column as well. -/
namespace MathPapers.Combinatorics.BKWLatinBorder

open Equiv Finset
open scoped BigOperators

abbrev I (n : ℕ) := Fin (n+1)
abbrev Latin (n : ℕ) := {a : I n → I n → I n // (∀ i, Function.Bijective (a i)) ∧ ∀ j, Function.Bijective (fun i => a i j)}
abbrev Bordered (n : ℕ) := {a : Latin n // ∀ j, a.val 0 j=j}
abbrev Reduced (n : ℕ) := {a : Bordered n // ∀ i, a.val.val i 0=i}
abbrev Fix (n : ℕ) := {f : Perm (I n) // f 0=0}

variable {n : ℕ}

noncomputable def rowPerm (a : Latin n) (i : I n) : Perm (I n) := Equiv.ofBijective (a.val i) (a.property.1 i)
noncomputable def colPerm (a : Latin n) (j : I n) : Perm (I n) := Equiv.ofBijective (fun i => a.val i j) (a.property.2 j)

noncomputable def firstCol (a : Bordered n) : Fix n := ⟨colPerm a.val 0,a.property 0⟩

def inverse (f : Fix n) : Fix n := ⟨f.val.symm, f.val.symm_apply_eq.mpr f.property.symm⟩

def permute (a : Bordered n) (f : Fix n) : Bordered n :=
  ⟨⟨fun i j => a.val.val (f.val i) j,
    fun i => a.val.property.1 (f.val i), fun j => (a.val.property.2 j).comp f.val.bijective⟩,
   fun j => by simpa [f.property] using a.property j⟩

noncomputable def normalize (a : Bordered n) : Reduced n :=
  ⟨permute a (inverse (firstCol a)), fun i => (firstCol a).val.apply_symm_apply i⟩

noncomputable def unnormalize (r : Reduced n) (f : Fix n) : Bordered n := permute r.val f

theorem first_restore (r : Reduced n) (f : Fix n) : firstCol (unnormalize r f) = f := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact r.property (f.val i)

theorem restore (a : Bordered n) : unnormalize (normalize a) (firstCol a) = a := by
  apply Subtype.ext; apply Subtype.ext; funext i j
  change a.val.val ((firstCol a).val.symm ((firstCol a).val i)) j = _
  rw [Equiv.symm_apply_apply]

noncomputable def borderEquiv (n : ℕ) : Bordered n ≃ Reduced n × Fix n where
  toFun a := (normalize a,firstCol a)
  invFun x := unnormalize x.1 x.2
  left_inv := restore
  right_inv := by
    rintro ⟨r,f⟩
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i j
      change r.val.val.val (f.val ((firstCol (unnormalize r f)).val.symm i)) j = _
      rw [first_restore,Equiv.apply_symm_apply]
    · exact first_restore r f

noncomputable def fixEquiv (n : ℕ) : Fix n ≃ Perm (Fin n) where
  toFun f := (Perm.decomposeFin f.val).2
  invFun f := ⟨Perm.decomposeFin.symm (0,f),Perm.decomposeFin_symm_apply_zero 0 f⟩
  left_inv f := by
    apply Subtype.ext
    have fst : (Perm.decomposeFin f.val).1=0 := by
      have h := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin f.val).1 (Perm.decomposeFin f.val).2
      rw [Prod.mk.eta,Equiv.symm_apply_apply] at h
      exact h.symm.trans f.property
    apply Perm.decomposeFin.injective
    rw [Perm.decomposeFin.apply_symm_apply]
    exact Prod.ext fst.symm rfl
  right_inv f := congrArg Prod.snd (Perm.decomposeFin.apply_symm_apply (0,f))

end MathPapers.Combinatorics.BKWLatinBorder
