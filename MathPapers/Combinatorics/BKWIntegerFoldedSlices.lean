import MathPapers.Combinatorics.BKWIntegerFoldedRanks
import MathPapers.Combinatorics.BKWPrimeFoldedTerms

/-! All binomial slices except the terminal one have the same signed integer
coefficient. The terminal slice would force a column rank larger than its order. -/
namespace MathPapers.Combinatorics.BKWIntegerFoldedSlices

open Finset MvPolynomial BKWPrimeFoldedTerms BKWPrimeFoldedRanks BKWIntegerFoldedRanks

noncomputable def slice {n : ℕ} (f : Equiv.Perm (Fin n)) (k : ℕ) : MvPolynomial (Slot n) ℤ :=
  clique (row n) * clique (col f) * X left ^ k * X right ^ (n+1-k)

noncomputable def powersAt {n : ℕ} (f : Equiv.Perm (Fin n)) (q r : P n) (k : ℕ) :
    Slot n →₀ ℕ := exp (row n) q + exp (col f) r + Finsupp.single left k + Finsupp.single right (n+1-k)

def weight {n : ℕ} (f : Equiv.Perm (Fin n)) : ℤ := (((value n).sign * (place f).sign : ℤˣ) : ℤ)

theorem integer_terms {n : ℕ} (v : Fin (n+2) → Slot n) :
    (clique v : MvPolynomial (Slot n) ℤ) = ∑ q : P n, monomial (exp v q) (q.sign:ℤ) := by
  classical
  rw [clique,←Matrix.det_vandermonde,←Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl
  intro q _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  have prod : ∀ t : Finset (Fin (n+2)), (∏ i ∈ t, X (v i) ^ (q i).val : MvPolynomial (Slot n) ℤ) =
      monomial (∑ i ∈ t, Finsupp.single (v i) (q i).val) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [monomial_zero']
    | @insert i t hi ih =>
      rw [prod_insert hi,sum_insert hi,ih,X_pow_eq_monomial,monomial_mul,one_mul]
  rw [prod,←map_intCast (C : ℤ →+* MvPolynomial (Slot n) ℤ),C_mul_monomial,mul_one]
  simp [exp]

theorem slice_terms {n : ℕ} (f : Equiv.Perm (Fin n)) (k : ℕ) :
    (slice f k).coeff (target n) =
      ∑ q : P n, ∑ r : P n, if powersAt f q r k = target n then (q.sign:ℤ)*(r.sign:ℤ) else 0 := by
  classical
  rw [slice,integer_terms,integer_terms,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,monomial_mul,monomial_mul,mul_one,mul_one,coeff_monomial]
  rfl

theorem powers_iff {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) (q r : P n) :
    powersAt f q r s.val=target n ↔ compatibleAt s f q r := by
  constructor
  · intro h
    have eq (v : Slot n) := congrArg (fun d : Slot n →₀ ℕ => d v) h
    have a := eq left
    have b := eq right
    have c := eq diagonal
    simp [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] at a b c
    refine ⟨a,b,c,?_⟩
    intro i
    simpa [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] using eq (offset (f i))
  · rintro ⟨a,b,c,d⟩
    apply Finsupp.ext
    intro v
    rcases v with u | u | u | i
    · simpa [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] using a
    · simpa [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] using b
    · simpa [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] using c
    · simpa [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] using d (f.symm i)

theorem terminal {n : ℕ} (f : Equiv.Perm (Fin n)) : (slice f (n+1)).coeff (target n)=0 := by
  classical
  rw [slice_terms]
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro r _
  apply if_neg
  intro h
  have eq := congrArg (fun d : Slot n →₀ ℕ => d right) h
  simp [powersAt,at_row,at_col,target,BKWPrimeFoldedTerms.read,Finsupp.single_apply] at eq
  exact (r 0).isLt.ne eq

local instance {n : ℕ} (s : Fin (n+1)) (q : P n) : Decidable (goodAt s q) :=
  inferInstanceAs (Decidable (q 0=s.rev.succ ∧ q 1=s.rev.castSucc))

theorem column_sum {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) (q : P n) :
    (∑ r : P n, if powersAt f q r s.val=target n then (q.sign:ℤ)*(r.sign:ℤ) else 0) =
      if goodAt s q then weight f else 0 := by
  classical
  by_cases ok : goodAt s q
  · rw [if_pos ok,Finset.sum_eq_single (partnerAt s f q),if_pos ((powers_iff ..).2 (constructed s f q ok))]
    · exact congrArg Units.val (pair_sign s f q)
    · intro r _ ne
      apply if_neg
      intro h
      exact ne (unique_column ((powers_iff ..).1 h) (constructed s f q ok))
    · simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro r _
    apply if_neg
    exact fun h => ok (forced ((powers_iff ..).1 h))

theorem coefficient_slice {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) :
    (slice f s.val).coeff (target n) = (n.factorial:ℤ) * weight f := by
  classical
  have count := congrArg (fun x : ℕ => (x:ℤ)) (count_slice s)
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at count
  rw [slice_terms,←count,Finset.sum_mul]
  simp only [column_sum]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp

end MathPapers.Combinatorics.BKWIntegerFoldedSlices
