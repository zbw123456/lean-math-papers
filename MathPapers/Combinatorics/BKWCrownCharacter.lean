import MathPapers.Combinatorics.BKWPrimeOrbit
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.GroupTheory.Perm.Sign

/-! The sign of a multiplier of a finite field gives a quadratic character.
The change of variables below is the one in mathlib's
`jacobiSum_nontrivial_inv`; this version only imports multiplicative characters. -/
namespace MathPapers.Combinatorics.BKWCrownCharacter

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def multiplier (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Fˣ →* ℤˣ :=
  Equiv.Perm.sign.comp (MulAction.toPermHom Fˣ F)

noncomputable def character (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℤ :=
  MulChar.ofUnitHom (multiplier F)

theorem character_unit (u : Fˣ) : character F (u : F) = (multiplier F u : ℤ) :=
  MulChar.ofUnitHom_coe _ _

theorem quadratic : (character F).IsQuadratic := by
  intro x
  by_cases zero : x = 0
  · exact Or.inl (zero ▸ (character F).map_zero)
  · let u := Units.mk0 x zero
    change character F (u : F) = 0 ∨ character F (u : F) = 1 ∨ character F (u : F) = -1
    rw [character_unit]
    rcases Int.units_eq_one_or (multiplier F u) with e | e <;> simp [e]

theorem mobius_sum (f : F → ℤ) :
    (∑ x ∈ univ \ {1}, f (x / (1 - x))) = ∑ x ∈ univ \ {-1}, f x := by
  refine sum_bij' (fun a _ => a / (1-a)) (fun b _ => b / (1+b))
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun _ _ => rfl)
  · simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hx ⊢
    intro bad
    have := (div_eq_iff (sub_ne_zero.mpr (Ne.symm hx))).mp bad
    apply one_ne_zero (α := F)
    linear_combination this
  · simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hy ⊢
    intro bad
    have := (div_eq_iff (fun h => hy (eq_neg_of_add_eq_zero_right h))).mp bad
    apply one_ne_zero (α := F)
    linear_combination -this
  · simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hx
    rw [eq_comm, ←sub_eq_zero] at hx
    field_simp
  · simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hy
    rw [eq_comm, neg_eq_iff_eq_neg, ←sub_eq_zero, sub_neg_eq_add] at hy
    field_simp

theorem sign_sum_eq (χ : MulChar F ℤ) (real : χ.IsQuadratic) :
    (∑ x : F, χ x * χ (1-x)) = (∑ x : F, χ x) - χ (-1) := by
  classical
  calc
    _ = ∑ x : F, χ (x / (1-x)) := by
      apply sum_congr rfl
      intro x _
      conv_lhs => rhs; rw [←real.inv, MulChar.inv_apply']
      rw [←map_mul, div_eq_mul_inv]
    _ = ∑ x ∈ univ \ {1}, χ (x / (1-x)) := by
      rw [sum_eq_sum_diff_singleton_add (mem_univ (1:F))]
      simp [χ.map_zero]
    _ = ∑ x ∈ univ \ {-1}, χ x := mobius_sum χ
    _ = _ := by
      rw [sum_eq_sum_diff_singleton_add (mem_univ (-1:F))]
      exact (add_sub_cancel_right _ _).symm

theorem residue_ne_zero {p : ℕ} [hp : Fact p.Prime] (odd : 2 < p)
    (χ : MulChar (ZMod p) ℤ) (real : χ.IsQuadratic) :
    ((∑ x : ZMod p, χ x * χ (1-x) : ℤ) : ZMod p) ≠ 0 := by
  rw [sign_sum_eq χ real]
  by_cases trivial : χ = 1
  · subst χ
    have atNeg : (1 : MulChar (ZMod p) ℤ) (-1) = 1 := MulChar.one_apply_coe (-1 : (ZMod p)ˣ)
    rw [MulChar.sum_one_eq_card_units, atNeg]
    have sz := Fintype.card_eq_card_units_add_one (α := ZMod p)
    rw [ZMod.card] at sz
    have eq : ((Fintype.card (ZMod p)ˣ : ℕ) : ℤ) - 1 = (p : ℤ) - 2 := by omega
    rw [eq]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, Int.cast_ofNat, neg_ne_zero]
    have h := ZMod.val_natCast_of_lt (n := p) odd
    intro hzero
    change (2 : ZMod p).val = 2 at h
    simp [hzero] at h
  · rw [MulChar.sum_eq_zero_of_ne_one trivial, zero_sub, Int.cast_neg, neg_ne_zero]
    have ne : χ (-1) ≠ 0 := (isUnit_neg_one.map χ).ne_zero
    rcases real (-1) with zero | pos | neg
    · exact (ne zero).elim
    · simp [pos]
    · simp [neg]

end MathPapers.Combinatorics.BKWCrownCharacter
