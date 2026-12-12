import MathPapers.Combinatorics.BKWPrimeFoldedValue

/-! The prime-two boundary, the seven-variable case at five, a sign change
under reordering offsets, and the obstruction to Frobenius at modulus four. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedExamples

open BKWPrimeFoldedRanks BKWPrimeFoldedTerms BKWPrimeFoldedOffsets BKWPrimeFoldedValue
open MvPolynomial Equiv

theorem two : (folded (Fin.revPerm (n:=1))).coeff (target 1) = 1 := by
  letI : Fact (Nat.Prime (1+1)) := ⟨by decide⟩
  exact (reversed_coefficient 1).trans (by decide)

theorem five : (folded (Fin.revPerm (n:=4))).coeff (target 4) = 4 := by
  letI : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
  exact (reversed_coefficient 4).trans (by decide)

theorem same_order_three : (folded (Equiv.refl (Fin 2))).coeff (target 2) = 1 := by
  letI : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
  have rev : (Fin.revPerm (n:=2)) = Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  have liftSign {n : ℕ} (f : Equiv.Perm (Fin n)) : (lift f).sign=f.sign := by simp [lift,Equiv.Perm.decomposeFin.symm_sign]
  have negative : (value 2).sign= -1 := by
    have eq := canonical_sign 2
    rw [place,liftSign,liftSign,rev,Equiv.Perm.sign_swap (by decide)] at eq
    simpa using congrArg (fun z : ℤˣ => -z) eq
  rw [coefficient_factorial,weight,negative,place,liftSign,liftSign]
  simp
  decide

theorem frobenius_fails_four :
    ((1 : ZMod 4) + 1)^4 ≠ (1:ZMod 4)^4 + 1^4 := by decide

end MathPapers.Combinatorics.BKWPrimeFoldedExamples
