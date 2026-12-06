import MathPapers.Combinatorics.RestrictedSums

/-! Boundary and sharpness checks for Alon's restricted-sum theorem. -/

open scoped BigOperators
open MvPolynomial MathPapers.Combinatorics.AlonRestricted

namespace MathPapers.Examples.Restricted

/-- A zero restriction admits no grid points; the nonzero-coefficient hypothesis matters. -/
theorem zero_restriction {σ R : Type*} [Fintype σ] [CommRing R]
    (A : σ → Finset R) : restrictedSums A (0 : MvPolynomial σ R) = ∅ := by
  classical
  ext z
  simp [mem_restrictedSums]

/-- The exponent-zero boundary is included, even over the smallest prime field. -/
theorem degree_zero_mod_two :
    1 ≤ (restrictedSums (fun _ : Unit => ({0} : Finset (ZMod 2)))
      (1 : MvPolynomial Unit (ZMod 2))).card ∧ 0 < 2 := by
  simpa using theorem_4_1 (σ := Unit) (by decide : Nat.Prime 2)
    (fun _ => {0}) 1 0 (by simp) (by simp) (by simp)

/-- The padding step does not require its length to be less than the characteristic. -/
theorem repeated_padding_mod_two :
    ∃ es : List (ZMod 2), es.length = 3 ∧ ∀ z ∈ ({0, 1} : Finset (ZMod 2)), z ∈ es :=
  exists_covering_list _ _ (by decide)

/-- A nonconstant restriction and a positive exponent: `h = X`, `A = {0,1,2}`. -/
theorem nonconstant_restriction_mod_five :
    2 ≤ (restrictedSums (fun _ : Unit => ({0, 1, 2} : Finset (ZMod 5)))
      (X () : MvPolynomial Unit (ZMod 5))).card ∧ 1 < 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcoeff : coeff (Finsupp.single () 2)
      ((linearSum : MvPolynomial Unit (ZMod 5)) ^
        ((Finsupp.single () 2).degree - (X () : MvPolynomial Unit (ZMod 5)).totalDegree) *
        X ()) ≠ 0 := by
    simp only [Finsupp.degree_single, totalDegree_X, Nat.reduceSub, linearSum,
      Fintype.sum_unique, pow_one]
    change coeff (Finsupp.single () 2) (X () * X () : MvPolynomial Unit (ZMod 5)) ≠ 0
    rw [← pow_two, coeff_X_pow]
    simp
  simpa only [Finsupp.degree_single, totalDegree_X, Nat.reduceSub, Nat.reduceAdd] using
    theorem_4_1 (by decide : Nat.Prime 5) (fun _ : Unit => {0, 1, 2}) (X ())
      (Finsupp.single () 2) (by intro i; cases i; simp only [Finsupp.single_eq_same]; decide)
      (by simp [totalDegree_X]) hcoeff

/-- The preceding lower bound is sharp: zero is excluded and the other values survive. -/
theorem nonconstant_restriction_sharp :
    restrictedSums (fun _ : Unit => ({0, 1, 2} : Finset (ZMod 5)))
      (X () : MvPolynomial Unit (ZMod 5)) = {1, 2} := by
  classical
  ext z
  rw [mem_restrictedSums]
  constructor
  · rintro ⟨v, hv, hn, hz⟩
    have hm := hv ()
    simp only [eval_X] at hn
    simp only [Fintype.sum_unique] at hz
    rw [← hz]
    simpa only [Finset.mem_insert, Finset.mem_singleton, hn, false_or] using hm
  · intro hz
    refine ⟨fun _ => z, ?_, ?_, ?_⟩
    · intro i
      exact Finset.mem_insert_of_mem hz
    · simpa only [eval_X] using (show z ≠ 0 by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · decide
        · rw [Finset.mem_singleton.mp hz]; decide)
    · simp

/-- In characteristic two the critical mixed coefficient cancels. -/
theorem critical_coefficient_cancels_mod_two :
    coeff (Finsupp.single false 1 + Finsupp.single true 1)
      ((linearSum : MvPolynomial Bool (ZMod 2)) ^ 2 * 1) = 0 := by
  classical
  have hfalse : Finsupp.single false 2 ≠
      Finsupp.single false 1 + Finsupp.single true 1 := by
    intro he
    have := congrArg (fun d : Bool →₀ ℕ => d true) he
    simp at this
  have htrue : Finsupp.single true 2 ≠
      Finsupp.single false 1 + Finsupp.single true 1 := by
    intro he
    have := congrArg (fun d : Bool →₀ ℕ => d false) he
    simp at this
  simp only [linearSum, Fintype.sum_bool, mul_one]
  rw [add_sq, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow,
    if_neg hfalse, if_neg htrue]
  have htwo : (2 : MvPolynomial Bool (ZMod 2)) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    simpa only [map_ofNat, map_zero] using
      congrArg (C : ZMod 2 → MvPolynomial Bool (ZMod 2)) hz
  simp [htwo]

/-- Dropping the coefficient hypothesis would assert three distinct residues modulo two. -/
theorem bound_fails_without_coefficient :
    ¬ 3 ≤ (restrictedSums (fun _ : Bool => (Finset.univ : Finset (ZMod 2)))
      (1 : MvPolynomial Bool (ZMod 2))).card := by
  have hc := Finset.card_le_univ (restrictedSums
    (fun _ : Bool => (Finset.univ : Finset (ZMod 2))) (1 : MvPolynomial Bool (ZMod 2)))
  simp only [ZMod.card] at hc
  omega

end MathPapers.Examples.Restricted
