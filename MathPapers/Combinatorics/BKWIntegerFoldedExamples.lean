import MathPapers.Combinatorics.BKWIntegerFoldedModuli

/-! Independent order-one and order-five boundaries, a concrete middle
binomial slice, a zero terminal slice, and a prime-square modulus. -/
namespace MathPapers.Combinatorics.BKWIntegerFoldedExamples

open BKWPrimeFoldedTerms BKWIntegerFoldedSlices BKWIntegerFoldedValue BKWPrimeFoldedOffsets

theorem order_one : (polynomial (Fin.revPerm (n:=0))).coeff (target 0) = 1 := by rw [standard]; decide

theorem order_five : (polynomial (Fin.revPerm (n:=4))).coeff (target 4) = 24 := by rw [standard]; decide

theorem middle_slice : (slice (Fin.revPerm (n:=4)) 2).coeff (target 4) = 24 ∧
    (slice (Fin.revPerm (n:=4)) 5).coeff (target 4) = 0 := by
  refine ⟨?_,terminal _⟩
  exact (coefficient_slice (n:=4) ⟨2,by decide⟩ Fin.revPerm).trans (by rw [weight,canonical_sign]; decide)

theorem order_nine : (((polynomial (Fin.revPerm (n:=8))).coeff (target 8) : ℤ) : ZMod 3) = 0 ∧
    (folded (Fin.revPerm (n:=8))).coeff (target 8) = 0 := by
  refine ⟨prime_power (p:=3) (k:=2) (by decide) (by decide) _,?_⟩
  by_contra non
  have bad := (BKWIntegerFoldedModuli.same_order (Fin.revPerm (n:=8)) (by decide)).1 non
  exact (by decide : ¬ (Nat.Prime (8+1) ∨ 8+1=4)) bad

end MathPapers.Combinatorics.BKWIntegerFoldedExamples
