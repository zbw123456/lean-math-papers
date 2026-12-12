import MathPapers.Combinatorics.BKWCrownOrbit
import MathPapers.Combinatorics.BKWCrownCharacter

/-! A normalized complete mapping and its complement are both permutations.
Recentring the argument acts on these mappings, with exactly the linear maps
of slopes different from zero and one as fixed points. -/
namespace MathPapers.Combinatorics.BKWCrownFunction

open BKWCrownOrbit MulAction Equiv
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

abbrev Complete (p : ℕ) [Fact p.Prime] :=
  {f : ZMod p → ZMod p // f 0 = 0 ∧ Function.Bijective f ∧ Function.Bijective (fun x => x - f x)}

abbrev Slope (p : ℕ) [Fact p.Prime] := {k : ZMod p // k ≠ 0 ∧ 1-k ≠ 0}

def shift (s : ZMod p) (f : Complete p) : Complete p := by
  refine ⟨fun x => f.val (x+s) - f.val s, by simp, ?_, ?_⟩
  · exact (Equiv.subRight (f.val s)).bijective.comp (f.property.2.1.comp (Equiv.addRight s).bijective)
  · have eq : (fun x => x - (f.val (x+s) - f.val s)) =
        fun x => ((x+s) - f.val (x+s)) - (s - f.val s) := by funext x; abel
    rw [eq]
    exact (Equiv.subRight (s - f.val s)).bijective.comp
      (f.property.2.2.comp (Equiv.addRight s).bijective)

instance action : MulAction (Translations p) (Complete p) where
  smul a f := shift a.toAdd f
  one_smul f := by
    apply Subtype.ext
    funext x
    change f.val (x+0) - f.val 0 = f.val x
    simp [f.property.1]
  mul_smul a b f := by
    apply Subtype.ext
    funext x
    change f.val (x+(a.toAdd+b.toAdd)) - f.val (a.toAdd+b.toAdd) =
      (f.val (x+a.toAdd+b.toAdd) - f.val b.toAdd) - (f.val (a.toAdd+b.toAdd) - f.val b.toAdd)
    rw [add_assoc, sub_sub_sub_cancel_right]

def linear (k : Slope p) : Complete p := by
  refine ⟨fun x => k.val*x, mul_zero _, ?_, ?_⟩
  · exact (Equiv.mulLeft₀ _ k.property.1).bijective
  · simp_rw [←one_sub_mul]
    exact (Equiv.mulLeft₀ _ k.property.2).bijective

theorem linear_fixed (k : Slope p) : linear k ∈ fixedPoints (Translations p) (Complete p) := by
  intro s
  apply Subtype.ext
  funext x
  change k.val * (x+s.toAdd) - k.val * s.toAdd = k.val*x
  rw [mul_add, add_sub_cancel_right]

abbrev Fixed (p : ℕ) [Fact p.Prime] := ↥(fixedPoints (Translations p) (Complete p))

theorem additive (f : Fixed p) (x y : ZMod p) : f.val.val (x+y) = f.val.val x + f.val.val y := by
  have h := congrArg (fun g : Complete p => g.val x) (f.property (Multiplicative.ofAdd y))
  exact sub_eq_iff_eq_add.mp h

theorem fixed_form (f : Fixed p) (x : ZMod p) : f.val.val x = f.val.val 1 * x := by
  have aux (n : ℕ) : f.val.val n = f.val.val 1 * (n : ZMod p) := by
    induction n with
    | zero => simp [f.val.property.1]
    | succ n ih => rw [Nat.cast_succ, additive, ih, mul_add, mul_one]
  simpa using aux x.val

def slope (f : Fixed p) : Slope p := by
  refine ⟨f.val.val 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (f.val.property.2.1.1 (h.trans f.val.property.1.symm))
  · intro h
    exact one_ne_zero (f.val.property.2.2.1 (a₁ := 1) (a₂ := 0) (by simp [h, f.val.property.1]))

def classification (p : ℕ) [Fact p.Prime] : Fixed p ≃ Slope p where
  toFun := slope
  invFun k := ⟨linear k, linear_fixed k⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => (fixed_form f x).symm))
  right_inv k := Subtype.ext (mul_one k.val)

end MathPapers.Combinatorics.BKWCrownFunction
