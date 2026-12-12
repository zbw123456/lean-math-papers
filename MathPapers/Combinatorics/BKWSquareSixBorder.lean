import MathPapers.Combinatorics.BKWLatinSign
import MathPapers.Combinatorics.BKWSquareSixColumns

/-! The surviving left and edge colour grids are exactly the seven-by-seven
Latin arrays with first row normalized. The ordered first column records
the six independently assigned left labels. -/
namespace MathPapers.Combinatorics.BKWSquareSixBorder

open Finset Equiv BKWLatinBorder BKWLatinSign BKWSquareSixColumns
open scoped BigOperators

abbrev Side := Fin 6
abbrev Color := Fin 7
abbrev Core := Side ⊕ (Side × Side)
abbrev Grid := Core → Color

def left (c : Grid) (i : Side) := c (.inl i)
def edge (c : Grid) (i j : Side) := c (.inr (i,j))
def row (c : Grid) (i : Side) : Color → Color := Fin.cons (left c i) (edge c i)
def col (c : Grid) (j : Side) : Color → Color := Fin.cons j.castSucc (fun i => edge c i j)

def Ready (c : Grid) : Prop := (∀ i, (left c i).val<6) ∧ Function.Injective (left c) ∧
  (∀ i, Function.Bijective (row c i)) ∧ (∀ j, Function.Bijective (col c j))

abbrev Live := {c : Grid // Ready c}

def advance : Perm Color := Equiv.addRight 1

theorem advance_succ (j : Side) : advance j.castSucc = j.succ := (by decide : ∀ i : Side, advance i.castSucc = i.succ) j

theorem advance_nonzero (z : Color) : advance z ≠ 0 ↔ z.val < 6 := (by decide : ∀ z : Color, advance z ≠ 0 ↔ z.val<6) z

theorem advance_sign : advance.sign = 1 := by
  have h := congrArg Equiv.Perm.sign (by decide : advance^7=1)
  rw [map_pow,map_one] at h
  simpa [pow_succ,Int.units_mul_self] using h

def borderedTable (c : Grid) : Color → Color → Color :=
  Fin.cons id (fun i => advance ∘ row c i)

theorem bordered_col (c : Grid) (j : Side) (i : Color) : borderedTable c i j.succ = advance (col c j i) := by
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (advance_succ j).symm

theorem bordered_left (c : Grid) : (fun i => borderedTable c i 0) = Fin.cons 0 (advance ∘ left c) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

def complete (c : Live) : Bordered 6 := by
  have rr (i : Color) : Function.Bijective (borderedTable c.val i) := by
    refine Fin.cases Function.bijective_id (fun k => advance.bijective.comp (c.property.2.2.1 k)) i
  have cc (j : Color) : Function.Bijective (fun i => borderedTable c.val i j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [bordered_left]
      apply Finite.injective_iff_bijective.mp
      exact Fin.cons_injective_of_injective (fun ⟨i,h⟩ => (advance_nonzero _).mpr (c.property.1 i) h)
        (advance.injective.comp c.property.2.1)
    · rw [show (fun i => borderedTable c.val i k.succ) = advance ∘ col c.val k from funext (bordered_col c.val k)]
      exact advance.bijective.comp (c.property.2.2.2 k)
  exact ⟨⟨borderedTable c.val,rr,cc⟩,fun _ => rfl⟩

def readBorder (a : Bordered 6) : Grid
  | .inl i => advance.symm (a.val.val i.succ 0)
  | .inr (i,j) => advance.symm (a.val.val i.succ j.succ)

theorem read_row (a : Bordered 6) (i : Side) : row (readBorder a) i = advance.symm ∘ a.val.val i.succ :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

theorem read_col (a : Bordered 6) (j : Side) : col (readBorder a) j = advance.symm ∘ (fun i => a.val.val i j.succ) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change j.castSucc = advance.symm (a.val.val 0 j.succ)
  rw [a.property]
  exact (advance.symm_apply_eq.mpr (advance_succ j).symm).symm

theorem read_ready (a : Bordered 6) : Ready (readBorder a) := by
  refine ⟨fun i => ?_,?_,fun i => ?_,fun j => ?_⟩
  · apply (advance_nonzero _).mp
    change advance (advance.symm (a.val.val i.succ 0)) ≠ 0
    rw [Equiv.apply_symm_apply]
    intro h
    exact i.succ_ne_zero ((a.val.property.2 0).injective (h.trans (a.property 0).symm))
  · intro i j h
    exact Fin.succ_injective _ ((a.val.property.2 0).injective (advance.symm.injective h))
  · rw [read_row]; exact advance.symm.bijective.comp (a.val.property.1 _)
  · rw [read_col]; exact advance.symm.bijective.comp (a.val.property.2 _)

def liveEquiv : Live ≃ Bordered 6 where
  toFun := complete
  invFun a := ⟨readBorder a,read_ready a⟩
  left_inv c := by
    apply Subtype.ext; funext v
    rcases v with i|⟨i,j⟩ <;> exact advance.symm_apply_apply _
  right_inv a := by
    apply Subtype.ext; apply Subtype.ext; funext i j
    refine Fin.cases (a.property j).symm (fun i => ?_) i
    refine Fin.cases (advance.apply_symm_apply _) (fun _ => advance.apply_symm_apply _) j

noncomputable def rowPerm0 (c : Live) (i : Side) : Perm Color := Equiv.ofBijective (row c.val i) (c.property.2.2.1 i)
noncomputable def colPerm0 (c : Live) (j : Side) : Perm Color := Equiv.ofBijective (col c.val j) (c.property.2.2.2 j)

theorem interior_value (c : Live) : interior (complete c) = (∏ i, (rowPerm0 c i).sign) * ∏ j, (colPerm0 c j).sign := by
  have r (i : Side) : rowPerm (complete c).val i.succ = (rowPerm0 c i).trans advance := Equiv.ext fun _ => rfl
  have s (j : Side) : colPerm (complete c).val j.succ = (colPerm0 c j).trans advance := Equiv.ext (bordered_col c.val j)
  simp only [interior,r,s,Equiv.Perm.sign_trans]
  rw [show Perm.sign advance = 1 from advance_sign]
  simp only [one_mul,mul_one]

end MathPapers.Combinatorics.BKWSquareSixBorder
