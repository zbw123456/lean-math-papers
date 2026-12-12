import MathPapers.Combinatorics.BKWCrownDivisorTwist
import MathPapers.Combinatorics.BKWCrownGeneralCoefficient

/-! Swap two fixed columns on just the translating rows. For an odd prime
this is sign-reversing. At two all signs agree and each orbit has size two. -/
namespace MathPapers.Combinatorics.BKWCrownDivisorCancel

open Equiv Finset BKWCrownDivisorAction BKWCrownDivisorTwist
open BKWLatinBorder BKWCrownGeneralCoefficient
open BKWCrownTransport (Idempotent)
open scoped Classical
variable {p r n : ℕ} [hp : Fact p.Prime]

theorem moved (s : Fixed p r) {i j : Fin r} (h : i ≠ j) : twist (swap i j) s ≠ s := by
  intro eq
  have v := congrArg (fun t : Fixed p r => t.val.val (.inl 0) (.inr i)) eq
  change s.val.val (.inl 0) (.inr (swap i j i)) = s.val.val (.inl 0) (.inr i) at v
  rw [swap_apply_left] at v
  exact h (Sum.inr.inj ((s.val.property.1 _).1 v)).symm

theorem unit_two (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with eq|eq <;> rw [eq] <;> decide

theorem opposite (s : Fixed p r) {i j : Fin r} (h : i ≠ j) :
    ((parity s.val : ℤ) : ZMod p) +
    ((parity (twist (swap i j) s).val : ℤ) : ZMod p) = 0 := by
  by_cases odd : 2 < p
  · rw [sign_twist odd,Perm.sign_swap h,mul_neg_one,Units.val_neg,Int.cast_neg,add_neg_cancel]
  · have le := hp.out.two_le
    obtain rfl : p=2 := by omega
    rw [unit_two,unit_two]
    decide

theorem cancel (two : 2 ≤ r) :
    (∑ s : Fixed p r, ((parity s.val : ℤ) : ZMod p)) = 0 := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have h : i ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  apply sum_involution (fun s _ => twist (swap i j) s)
    (fun s _ => opposite s h) (fun s _ _ => moved s h) (fun _ _ => mem_univ _)
  intro s _
  exact untwist (swap i j) s

noncomputable def transport (e : Fin (n+1) ≃ Point p r) :
    Idempotent n ≃ Square p r where
  toFun a := ⟨fun i j => e (a.val.val (e.symm i) (e.symm j)),
    fun i => e.bijective.comp ((a.val.property.1 _).comp e.symm.bijective),
    fun j => e.bijective.comp ((a.val.property.2 _).comp e.symm.bijective),
    fun i => by simp [a.property]⟩
  invFun b := ⟨⟨fun i j => e.symm (b.val (e i) (e j)),
    fun i => e.symm.bijective.comp ((b.property.1 _).comp e.bijective),
    fun j => e.symm.bijective.comp ((b.property.2.1 _).comp e.bijective)⟩,
    fun i => by simp [b.property.2.2]⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    simp
  right_inv b := by
    apply Subtype.ext
    funext i j
    simp

theorem transport_sign (e : Fin (n+1) ≃ Point p r) (a : Idempotent n) :
    parity (transport e a) = BKWLatinSign.sign a.val := by
  have rows (i : Point p r) : row (transport e a) i = e.permCongr (rowPerm a.val (e.symm i)) :=
    Equiv.ext fun _ => rfl
  have c (j : Point p r) : col (transport e a) j = e.permCongr (colPerm a.val (e.symm j)) :=
    Equiv.ext fun _ => rfl
  simp only [parity, BKWLatinSign.sign, rows, c, Perm.sign_permCongr]
  exact congrArg₂ (· * ·) (Equiv.prod_comp e.symm (fun i => (rowPerm a.val i).sign))
    (Equiv.prod_comp e.symm (fun j => (colPerm a.val j).sign))

theorem excess_zero (gap : p+2 ≤ n+1) : (excess n : ZMod p) = 0 := by
  let r := n+1-p
  have two : 2 ≤ r := by omega
  let e := Fintype.equivOfCardEq (α := Fin (n+1)) (β := Point p r) (by simp [Point]; omega)
  have h := (sum_fixed (p := p) r).trans (cancel two)
  rw [←(transport e).sum_comp (fun b => ((parity b : ℤ) : ZMod p))] at h
  simpa only [transport_sign,excess,Int.cast_sum] using h

theorem excess_dvd (gap : p+2 ≤ n+1) : (p : ℤ) ∣ excess n :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (excess_zero gap)

end MathPapers.Combinatorics.BKWCrownDivisorCancel
