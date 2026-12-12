import MathPapers.Combinatorics.BKWFiveFolded
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases

/-! Expansion of the seven-variable polynomial by two Vandermonde determinants.
The two Frobenius terms are kept separate to check both possible exponents
at the right-shore variable. -/
namespace MathPapers.Combinatorics.BKWFiveFoldedTerms

open Finset MvPolynomial BKWFiveFolded
open scoped BigOperators

abbrev P := Equiv.Perm (Fin 6)
abbrev F := ZMod 5

def sign (q : P) : F := ((q.sign : ℤ) : F)

noncomputable def exp (v : Fin 6 → Slot) (q : P) : Slot →₀ ℕ :=
  ∑ i, Finsupp.single (v i) (q i).val

theorem clique_terms (v : Fin 6 → Slot) :
    (clique v : MvPolynomial Slot F) = ∑ q : P, monomial (exp v q) (sign q) := by
  classical
  rw [clique,←Matrix.det_vandermonde,←Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl
  intro q _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  have prod : ∀ t : Finset (Fin 6), (∏ i ∈ t, X (v i) ^ (q i).val : MvPolynomial Slot F) =
      monomial (∑ i ∈ t, Finsupp.single (v i) (q i).val) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [monomial_zero']
    | @insert i t hi ih =>
      rw [prod_insert hi,sum_insert hi,ih,X_pow_eq_monomial,monomial_mul,one_mul]
  rw [prod,←map_intCast (C : F →+* MvPolynomial Slot F), C_mul_monomial,mul_one]
  rfl

noncomputable def powers (q p : P) (j : Slot) : Slot →₀ ℕ :=
  exp row q + exp col p + Finsupp.single j 5

theorem at_row (q : P) (j : Slot) : exp row q j =
    ![(q 0).val,0,(q 1).val,(q 2).val,(q 3).val,(q 4).val,(q 5).val] j := by
  fin_cases j <;> simp [exp,Fin.sum_univ_succ,row,Finsupp.single_apply]

theorem at_col (p : P) (j : Slot) : exp col p j =
    ![0,(p 0).val,(p 1).val,(p 5).val,(p 4).val,(p 3).val,(p 2).val] j := by
  fin_cases j <;> simp [exp,Fin.sum_univ_succ,col,Finsupp.single_apply]

theorem coefficient_side (j : Slot) :
    (clique row * clique col * X j ^ 5 : MvPolynomial Slot F).coeff target =
      ∑ q : P, ∑ p : P, if powers q p j = target then sign q * sign p else 0 := by
  classical
  rw [clique_terms,clique_terms,Finset.sum_mul,Finset.sum_mul,coeff_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.mul_sum,Finset.sum_mul,coeff_sum]
  apply sum_congr rfl
  intro p _
  rw [X_pow_eq_monomial,monomial_mul,monomial_mul,mul_one,coeff_monomial]
  rfl

theorem impossible_left (q p : P) : powers q p 0 ≠ target := by
  intro bad
  have eq := congrArg (fun d : Slot →₀ ℕ => d 1) bad
  simp only [powers,Finsupp.add_apply,at_row,at_col,Finsupp.single_eq_of_ne (by decide : (0:Slot)≠1),
    target_apply,degreeAt] at eq
  change 0 + (p 0).val + 0 = 6 at eq
  exact (p 0).isLt.ne (by omega)

theorem coefficient_sum : folded.coeff target =
    ∑ q : P, ∑ p : P, if powers q p 1 = target then sign q * sign p else 0 := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : CharP (MvPolynomial Slot F) 5 := ⟨fun n => by
    rw [← C_eq_coe_nat,← C_0,C_inj,CharP.cast_eq_zero_iff F 5]⟩
  rw [folded,sub_pow_char,mul_sub,coeff_sub,coefficient_side,coefficient_side]
  simp [impossible_left]

end MathPapers.Combinatorics.BKWFiveFoldedTerms
