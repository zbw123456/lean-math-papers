import MathPapers.Combinatorics.BKWPrimeOrbit

/-! Any invariant finite-field weight on a finite cyclic p-set can be summed
on its fixed points modulo p. This applies the finite p-group orbit congruence separately
on each fiber of the weight. -/
namespace MathPapers.Combinatorics.BKWCrownOrbit

open MulAction Finset
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]
abbrev Translations (p : ℕ) := Multiplicative (ZMod p)

variable {A : Type*} [Fintype A] [MulAction (Translations p) A]

def weightAction (w : A → ZMod p) (stable : ∀ (s : Translations p) a, w (s • a) = w a) (c : ZMod p) :
    MulAction (Translations p) {a // w a = c} where
  smul s a := ⟨s • a.val, (stable _ _).trans a.property⟩
  one_smul a := Subtype.ext (one_smul _ a.val)
  mul_smul s t a := Subtype.ext (mul_smul s t a.val)

noncomputable def fixedFiber (w : A → ZMod p) (stable : ∀ (s : Translations p) a, w (s • a) = w a) (c : ZMod p) :
    letI := weightAction w stable c
    fixedPoints (Translations p) {a // w a = c} ≃ {a : fixedPoints (Translations p) A // w a.val = c} := by
  letI := weightAction w stable c
  exact
    { toFun := fun a => ⟨⟨a.val.val, fun s => congrArg Subtype.val (a.property s)⟩, a.val.property⟩
      invFun := fun a => ⟨⟨a.val.val, a.property⟩, fun s => Subtype.ext (a.val.property s)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [MulAction (Translations p) A] in
theorem by_weight (w : A → ZMod p) :
    (∑ a, w a) = ∑ c, (Nat.card {a // w a = c} : ZMod p) * c := by
  classical
  rw [←Fintype.sum_fiberwise w (fun x => w x)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _x : {a // w a = c}, c := sum_congr rfl fun a _ => a.property
    _ = _ := by simp [Nat.card_eq_fintype_card]

open scoped Classical in
theorem fixed_weight (w : A → ZMod p) (stable : ∀ (s : Translations p) a, w (s • a) = w a) :
    (∑ a, w a) = ∑ a : fixedPoints (Translations p) A, w a.val := by
  classical
  rw [by_weight w, by_weight (fun a : fixedPoints (Translations p) A => w a.val)]
  apply sum_congr rfl
  intro c _
  letI := weightAction w stable c
  have group : IsPGroup p (Translations p) :=
    IsPGroup.of_card (n := 1) (by simp [Translations, Nat.card_eq_fintype_card])
  have eq := (ZMod.eq_iff_modEq_nat p).mpr (group.card_modEq_card_fixedPoints {a // w a = c})
  rw [Nat.card_congr (fixedFiber w stable c)] at eq
  rw [eq]

end MathPapers.Combinatorics.BKWCrownOrbit
