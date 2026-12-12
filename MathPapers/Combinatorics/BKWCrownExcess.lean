import MathPapers.Combinatorics.BKWCrownDiagonal

/-! The row-column sign excess of idempotent Latin squares of odd prime
order is nonzero modulo the order. The diagonal is prescribed pointwise. -/
namespace MathPapers.Combinatorics.BKWCrownExcess

open BKWCrownDiagonal BKWCrownFixed BKWCrownOrbit BKWCrownFunction Equiv Finset
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def row (a : Square p) (i : ZMod p) : Perm (ZMod p) :=
  Equiv.ofBijective _ (a.property.1 i)
noncomputable def column (a : Square p) (j : ZMod p) : Perm (ZMod p) :=
  Equiv.ofBijective _ (a.property.2.1 j)
noncomputable def parity (a : Square p) : ℤˣ :=
  (∏ i, (row a i).sign) * ∏ j, (column a j).sign

theorem conjugate (e f g : Perm (ZMod p)) (h : ∀ x, g x = e.symm (f (e x))) :
    g.sign = f.sign := by
  have eq : g = (e.trans f).trans e.symm := Equiv.ext h
  rw [eq, Perm.sign_trans, Perm.sign_trans, Perm.sign_symm]
  calc
    _ = f.sign * (e.sign * e.sign) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, mul_one]

theorem invariant (a : Square p) (s : ZMod p) : parity (move s a) = parity a := by
  have r (i : ZMod p) : (row (move s a) i).sign = (row a (i+s)).sign :=
    conjugate (Equiv.addRight s) _ _ (fun _ => sub_eq_add_neg _ _)
  have c (j : ZMod p) : (column (move s a) j).sign = (column a (j+s)).sign :=
    conjugate (Equiv.addRight s) _ _ (fun _ => sub_eq_add_neg _ _)
  simp only [parity,r,c]
  exact congrArg₂ (· * ·) (Equiv.prod_comp (Equiv.addRight s) (fun i => (row a i).sign))
    (Equiv.prod_comp (Equiv.addRight s) (fun j => (column a j).sign))

theorem extend_weight (odd : 2 < p) (f : Complete p) : parity (extend f) = weight f := by
  have r (i : ZMod p) : (row (extend f) i).sign = (first f).sign := by
    apply conjugate (Equiv.subRight i)
    intro x
    change i + f.val (x-i) = f.val (x-i) + i
    exact add_comm _ _
  have c (j : ZMod p) : (column (extend f) j).sign = (second f).sign := by
    apply conjugate (Equiv.subLeft j)
    intro x
    apply (Equiv.subLeft j).eq_symm_apply.mpr
    change j - (x + f.val (j-x)) = j-x - f.val (j-x)
    abel
  have modtwo : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  simp only [parity, r, c, prod_const, card_univ, ZMod.card, weight]
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (second f).sign, modtwo, pow_one, pow_one]

theorem excess_mod (odd : 2 < p) :
    (∑ a : Square p, ((parity a : ℤ) : ZMod p)) ≠ 0 := by
  have stable (s : Translations p) (a : Square p) :
      ((parity (s • a) : ℤ) : ZMod p) = ((parity a : ℤ) : ZMod p) := by
    change ((parity (move s.toAdd a) : ℤ) : ZMod p) = _
    rw [invariant]
  rw [fixed_weight (fun a : Square p => ((parity a : ℤ) : ZMod p)) stable]
  rw [←(correspondence p).symm.sum_comp (fun a : Invariant p => ((parity a.val : ℤ) : ZMod p))]
  change (∑ f : Complete p, ((parity (extend f) : ℤ) : ZMod p)) ≠ 0
  simp only [extend_weight odd]
  exact complete_nonzero odd

theorem excess_ne_zero (odd : 2 < p) : (∑ a : Square p, (parity a : ℤ)) ≠ 0 := by
  intro h
  apply excess_mod odd
  rw [←Int.cast_sum, h, Int.cast_zero]

end MathPapers.Combinatorics.BKWCrownExcess
