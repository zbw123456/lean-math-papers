import MathPapers.Combinatorics.BKWCrownTransport
import Mathlib.GroupTheory.Perm.Option

/-! Translate the finite points of an idempotent square and fix infinity. -/
namespace MathPapers.Combinatorics.BKWCrownPlusAction

open Equiv Finset BKWCrownOrbit MulAction
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev Point (p : ℕ) := Option (ZMod p)
abbrev Square (p : ℕ) [Fact p.Prime] :=
  {a : Point p → Point p → Point p // (∀ i, Function.Bijective (a i)) ∧
    (∀ j, Function.Bijective (fun i => a i j)) ∧ ∀ i, a i i = i}

noncomputable def row (a : Square p) (i : Point p) : Perm (Point p) :=
  Equiv.ofBijective _ (a.property.1 i)
noncomputable def col (a : Square p) (j : Point p) : Perm (Point p) :=
  Equiv.ofBijective _ (a.property.2.1 j)
noncomputable def parity (a : Square p) : ℤˣ :=
  (∏ i, (row a i).sign) * ∏ j, (col a j).sign

def shift (s : ZMod p) : Perm (Point p) := (Equiv.addRight s).optionCongr

theorem shift_add (s t : ZMod p) (x : Point p) : shift (s+t) x = shift t (shift s x) := by
  cases x <;> simp [shift,add_assoc]

theorem shift_inverse (s : ZMod p) (x : Point p) : (shift s).symm x = shift (-s) x := by
  apply (shift s).symm_apply_eq.mpr
  rw [←shift_add,neg_add_cancel]
  cases x <;> simp [shift]

def move (s : ZMod p) (a : Square p) : Square p :=
  ⟨fun i j => (shift s).symm (a.val (shift s i) (shift s j)),
    fun i => (shift s).symm.bijective.comp ((a.property.1 _).comp (shift s).bijective),
    fun j => (shift s).symm.bijective.comp ((a.property.2.1 _).comp (shift s).bijective),
    fun i => by simp [a.property.2.2]⟩

instance action : MulAction (Translations p) (Square p) where
  smul s a := move s.toAdd a
  one_smul a := by
    apply Subtype.ext
    funext i j
    have z (x : Point p) : shift 0 x = x := by cases x <;> simp [shift]
    change (shift 0).symm (a.val (shift 0 i) (shift 0 j)) = _
    simp only [shift_inverse,neg_zero,z]
  mul_smul s t a := by
    apply Subtype.ext
    funext i j
    change (move (s.toAdd+t.toAdd) a).val i j = (move s.toAdd (move t.toAdd a)).val i j
    simp only [move,shift_inverse,neg_add_rev,shift_add]

abbrev Fixed (p : ℕ) [Fact p.Prime] := ↥(fixedPoints (Translations p) (Square p))

theorem covar (a : Fixed p) (s : ZMod p) (x y : Point p) :
    a.val.val (shift s x) (shift s y) = shift s (a.val.val x y) :=
  (shift s).symm_apply_eq.mp
    (congrArg (fun b : Square p => b.val x y) (a.property (Multiplicative.ofAdd s)))

theorem fixed_of (a : Square p) (h : ∀ s x y, a.val (shift s x) (shift s y) =
    shift s (a.val x y)) : a ∈ fixedPoints (Translations p) (Square p) := by
  intro s
  apply Subtype.ext
  funext x y
  exact (shift s.toAdd).symm_apply_eq.mpr (h _ _ _)

theorem invariant (a : Square p) (s : ZMod p) : parity (move s a) = parity a := by
  have r (i) : row (move s a) i = (shift s).symm.permCongr (row a (shift s i)) :=
    Equiv.ext fun _ => rfl
  have c (j) : col (move s a) j = (shift s).symm.permCongr (col a (shift s j)) :=
    Equiv.ext fun _ => rfl
  simp only [parity,r,c,Perm.sign_permCongr]
  exact congrArg₂ (· * ·) (Equiv.prod_comp (shift s) (fun i => (row a i).sign))
    (Equiv.prod_comp (shift s) (fun j => (col a j).sign))


noncomputable instance squareFintype (q : ℕ) [Fact q.Prime] : Fintype (Square q) :=
  Fintype.ofFinite _

theorem sum_fixed :
    (∑ a : Square p, ((parity a : ℤ) : ZMod p)) =
    ∑ a : Fixed p, ((parity a.val : ℤ) : ZMod p) := by
  apply fixed_weight (fun a : Square p => ((parity a : ℤ) : ZMod p))
  intro s a
  change ((parity (move s.toAdd a) : ℤ) : ZMod p) = _
  rw [invariant]

end MathPapers.Combinatorics.BKWCrownPlusAction
