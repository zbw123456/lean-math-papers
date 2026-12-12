import MathPapers.Combinatorics.BKWIntegerFoldedValue
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.NormNum

/-! Reduction at the order itself: every prime and the exceptional composite
four give a nonzero residue. Two separately occurring factors in the factorial
give divisibility for all other composite orders. -/
namespace MathPapers.Combinatorics.BKWIntegerFoldedModuli

open MvPolynomial BKWPrimeFoldedRanks BKWPrimeFoldedTerms BKWIntegerFoldedSlices BKWIntegerFoldedValue

theorem two_factors {a b k : ℕ} (aPositive : 0<a) (distinct : a<b) (bSmall : b≤k) :
    a*b ∣ k.factorial := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  apply dvd_trans _ (Nat.factorial_dvd_factorial bSmall)
  rw [Nat.factorial_succ]
  simpa only [Nat.mul_comm a (j+1)] using Nat.mul_dvd_mul_left (j+1) (Nat.dvd_factorial aPositive (show a≤j by omega))

theorem composite_product {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (other : a*b≠4) :
    a*b ∣ (a*b-1).factorial := by
  have above₁ : a<a*b := by have := Nat.mul_le_mul_left a hb; omega
  have above₂ : b<a*b := by have := Nat.mul_le_mul_right b ha; omega
  obtain h | e | h := lt_trichotomy a b
  · exact two_factors (by omega) h (by omega)
  · subst b
    have three : 3≤a := by
      by_contra! h
      have A : a=2 := by omega
      exact other (by rw [A])
    have sq := Nat.mul_le_mul_right a three
    have both := two_factors (a:=a) (b:=2*a) (k:=a*a-1) (by omega) (by omega) (by omega)
    have multiple : a*a ∣ a*(2*a) := by
      rw [←Nat.mul_assoc,Nat.mul_right_comm]
      exact Nat.dvd_mul_right _ _
    exact multiple.trans both
  · rw [Nat.mul_comm]
    exact two_factors (by omega) h (by rw [Nat.mul_comm]; omega)

theorem composite_factorial {N : ℕ} (large : 1<N) (notPrime : ¬N.Prime) (other : N≠4) :
    N ∣ (N-1).factorial := by
  obtain ⟨a,divisor,aLarge,aSmall⟩ := Nat.exists_dvd_of_not_prime2 large notPrime
  obtain ⟨b,rfl⟩ := divisor
  have bLarge : 2≤b := by
    by_contra! small
    interval_cases b <;> simp_all
  exact composite_product aLarge bLarge other

theorem maps_to_folded {n : ℕ} (f : Equiv.Perm (Fin n)) :
    MvPolynomial.map (Int.castRingHom (ZMod (n+1))) (polynomial f) = folded f := by
  simp [polynomial,folded,clique,map_prod]

theorem same_order {n : ℕ} (f : Equiv.Perm (Fin n)) (pos : 1<n+1) :
    (folded f).coeff (target n) ≠ 0 ↔ (n+1).Prime ∨ n+1=4 := by
  rw [←maps_to_folded,MvPolynomial.coeff_map,Int.coe_castRingHom,exact_coefficient]
  push_cast
  let u := ((value n).sign*(place f).sign : ℤˣ)
  let w : (ZMod (n+1))ˣ := Units.map (Int.castRingHom (ZMod (n+1))).toMonoidHom u
  have asUnit : ((weight f : ℤ) : ZMod (n+1)) = (w : ZMod (n+1)) := rfl
  change (-1 : ZMod (n+1))^(n+2) * ((n.factorial:ZMod (n+1)) * ((weight f:ℤ):ZMod (n+1))) ≠ 0 ↔ _
  rw [asUnit]
  letI : Fact (1<n+1) := ⟨pos⟩
  have negUnit : IsUnit ((-1 : ZMod (n+1))^(n+2)) := (isUnit_one.neg).pow _
  have product : (-1 : ZMod (n+1))^(n+2) * ((n.factorial:ZMod (n+1))*(w:ZMod (n+1))) = 0 ↔ (n.factorial:ZMod (n+1))=0 := by
    rw [negUnit.mul_right_eq_zero,w.isUnit.mul_left_eq_zero]
  apply Iff.trans (not_congr product)
  constructor
  · intro non
    by_contra! h
    apply non
    exact (CharP.cast_eq_zero_iff (ZMod (n+1)) (n+1) n.factorial).2 (by simpa using composite_factorial pos h.1 (by omega))
  · rintro (pr | four)
    · letI : Fact (n+1).Prime := ⟨pr⟩
      have fac : (n.factorial:ZMod (n+1))= -1 := by simpa using ZMod.wilsons_lemma (n+1)
      rw [fac]
      exact neg_ne_zero.mpr one_ne_zero
    · obtain rfl : n=3 := by omega
      decide

theorem four_exact : (polynomial (Fin.revPerm (n:=3))).coeff (target 3) = -6 ∧
    (folded (Fin.revPerm (n:=3))).coeff (target 3) = 2 := by
  have e : (polynomial (Fin.revPerm (n:=3))).coeff (target 3) = -6 := by rw [standard]; decide
  refine ⟨e,?_⟩
  rw [←maps_to_folded,MvPolynomial.coeff_map,e,Int.coe_castRingHom]
  decide

end MathPapers.Combinatorics.BKWIntegerFoldedModuli
