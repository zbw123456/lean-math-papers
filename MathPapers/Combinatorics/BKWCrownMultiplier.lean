import MathPapers.Combinatorics.BKWCrownGeneralPolynomial
import Mathlib.FieldTheory.Finite.Basic

/-! A Vandermonde determinant computes the sign of multiplication in a
prime field. This gives the exact residue of the complete mapping sum. -/
namespace MathPapers.Combinatorics.BKWCrownMultiplier

open Finset Equiv BKWCrownCharacter BKWCrownGeneralPolynomial
variable {n p : ℕ}

theorem scaled {K : Type*} [Field K] (x : Fin (n+1) → K) (a : K) :
    (Matrix.vandermonde (fun i => a*x i)).det =
      a ^ pairs n * (Matrix.vandermonde x).det := by
  have count : (∏ i : Fin (n+1), ∏ _j ∈ Ioi i, a) = a ^ pairs n := by
    simp only [pairs,prod_const,sum_const,smul_eq_mul,mul_one,prod_pow_eq_pow_sum]
  simp only [Matrix.det_vandermonde,←mul_sub,prod_mul_distrib,count]

theorem multiplier_power [Fact (n+1).Prime] (e : Fin (n+1) ≃ ZMod (n+1))
    (a : (ZMod (n+1))ˣ) :
    ((multiplier (ZMod (n+1)) a : ℤ) : ZMod (n+1)) = (a : ZMod (n+1))^pairs n := by
  let σ : Perm (Fin (n+1)) := e.symm.permCongr (MulAction.toPermHom (ZMod (n+1))ˣ (ZMod (n+1)) a)
  have read (i : Fin (n+1)) : e (σ i) = (a : ZMod (n+1)) * e i := e.apply_symm_apply _
  have reindex : Matrix.vandermonde (fun i => (a : ZMod (n+1))*e i) =
      (Matrix.vandermonde e).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply,read]
  have sg : σ.sign = multiplier (ZMod (n+1)) a := by simp only [σ,multiplier,Perm.sign_permCongr,MonoidHom.comp_apply]
  have nz := Matrix.det_vandermonde_ne_zero_iff.mpr e.injective
  apply mul_right_cancel₀ nz
  rw [←scaled,reindex,Matrix.det_permute,sg]

theorem pair_count [hp : Fact (n+1).Prime] (odd : 2 < n+1) :
    pairs n = (n+1)*(n/2) := by
  have h := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have eq : n = n/2 + n/2 := by omega
  have two := double_pairs n
  nth_rw 4 [eq] at two
  rw [mul_add] at two
  omega

theorem value [Fact p.Prime] (odd : 2 < p) (x : ZMod p) :
    (character (ZMod p) x : ZMod p) = x ^ ((p-1)/2) := by
  cases p with
  | zero => omega
  | succ n =>
    by_cases zero : x = 0
    · rw [zero,(character (ZMod (n+1))).map_zero,Int.cast_zero,zero_pow (by omega)]
    let u := Units.mk0 x zero
    let e := Fintype.equivOfCardEq (α := Fin (n+1)) (β := ZMod (n+1)) (by simp)
    change (character (ZMod (n+1)) (u : ZMod (n+1)) : ZMod (n+1)) = x ^ (n/2)
    rw [character_unit,multiplier_power e,pair_count odd,pow_mul,ZMod.pow_card]
    rfl

theorem character_sum [Fact p.Prime] (odd : 2 < p) :
    ((∑ x : ZMod p, character (ZMod p) x : ℤ) : ZMod p) = 0 := by
  simp only [Int.cast_sum,value odd]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rw [ZMod.card]; omega)

theorem weight_sum [Fact p.Prime] (odd : 2 < p) :
    (∑ u : BKWCrownFunction.Complete p, ((BKWCrownFixed.weight u : ℤ) : ZMod p)) =
      -((-1 : ZMod p)^((p-1)/2)) := by
  rw [BKWCrownFixed.complete_sum odd,sign_sum_eq _ quadratic,Int.cast_sub,
    character_sum odd,value odd,zero_sub]

end MathPapers.Combinatorics.BKWCrownMultiplier
