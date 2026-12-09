import MathPapers.Combinatorics.BKWSevenDensity
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-! Mod-two incidence applies to orientable and nonorientable surfaces.
The rank proof is the component-potential argument also used in the project's
spherical rotation formalization, here over the field of two elements. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenIncidence
open Finset Matrix Module
abbrev K := ZMod 2
variable {V E F : Type*}

def arc (a b : E → V) (x y : V) := ∃ e, a e=x ∧ b e=y
abbrev Region (a b : E → V) := Quot (arc a b)

def cls (a b : E → V) (v : V) : Region a b := Quot.mk _ v

theorem same_class (a b : E → V) (e) : cls a b (a e)=cls a b (b e) := Quot.sound ⟨e,rfl,rfl⟩

def inc [DecidableEq V] (a b : E → V) : Matrix V E K := fun x e =>
  (if a e=x then 1 else 0) - (if b e=x then 1 else 0)

def grad (a b : E → V) : (V → K) →ₗ[K] (E → K) where
  toFun z e := z (a e)-z (b e)
  map_add' x y := by ext; dsimp; ring
  map_smul' k x := by ext; dsimp; ring

theorem trans_gradient [Fintype V] [DecidableEq V] (a b : E → V) : (inc a b).transpose.mulVecLin = grad a b := by
  apply LinearMap.ext; intro z; funext e
  change (∑ i, ((if a e=i then (1:K) else 0)-(if b e=i then 1 else 0))*z i) = _
  simp [sub_mul,sum_sub_distrib,ite_mul,grad]

def potentials (a b : E → V) : (Region a b → K) ≃ₗ[K] LinearMap.ker (grad a b) where
  toFun z := ⟨fun x => z (cls a b x),by ext e; change z _ - z _ = 0; rw [same_class,sub_self]⟩
  invFun z := Quot.lift z.val (by rintro x y ⟨e,rfl,rfl⟩; exact sub_eq_zero.mp (congrFun z.property e))
  left_inv f := by funext x; induction x using Quot.ind; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_formula [Fintype V] [DecidableEq V] [Fintype E] (a b : E → V) :
    (inc a b).rank + Nat.card (Region a b) = Fintype.card V := by
  classical
  letI := Fintype.ofFinite (Region a b)
  have h := (potentials a b).finrank_eq
  have rank := (grad a b).finrank_range_add_finrank_ker
  simp only [←h,Module.finrank_pi] at rank
  have eq : (inc a b).transpose.rank = finrank K (LinearMap.range (grad a b)) := by
    change finrank K (LinearMap.range (inc a b).transpose.mulVecLin)=_
    rw [trans_gradient]
  rwa [←eq,Matrix.rank_transpose,←Nat.card_eq_fintype_card (α := Region a b)] at rank

theorem const_of_grad [Subsingleton (Region a b)] (z : V → K) (h : grad a b z=0) (v w : V) : z v=z w := by
  let g := Quot.lift z (r := arc a b) (by rintro x y ⟨e,rfl,rfl⟩; exact sub_eq_zero.mp (congrFun h e))
  exact congrArg g (Subsingleton.elim (cls a b v) (cls a b w))

end MathPapers.Combinatorics.BKWSevenIncidence
