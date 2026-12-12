import MathPapers.Combinatorics.BKWPrimeFoldedRanks
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Lemmas

/-! The actual two-star folded polynomial. The slot for the diagonal offset
has target n and the n ordinary offsets have target n+1. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedTerms

open Finset MvPolynomial BKWPrimeFoldedRanks
open scoped BigOperators

abbrev Slot (n : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Fin n
abbrev left {n : ℕ} : Slot n := .inl ()
abbrev right {n : ℕ} : Slot n := .inr (.inl ())
abbrev diagonal {n : ℕ} : Slot n := .inr (.inr (.inl ()))
abbrev offset {n : ℕ} (i : Fin n) : Slot n := .inr (.inr (.inr i))

def read {n : ℕ} (a b c : ℕ) (u : Fin n → ℕ) : Slot n → ℕ
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr (.inl _)) => c
  | .inr (.inr (.inr i)) => u i

def row (n : ℕ) : Fin (n+2) → Slot n := Fin.cons left (Fin.cons diagonal offset)

def col {n : ℕ} (f : Equiv.Perm (Fin n)) : Fin (n+2) → Slot n :=
  Fin.cons right (Fin.cons diagonal (fun i => offset (f i)))

noncomputable def target (n : ℕ) : Slot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (read (n+1) (n+2) n (fun _ => n+1))

noncomputable def clique {n : ℕ} {R : Type*} [CommRing R] (v : Fin (n+2) → Slot n) : MvPolynomial (Slot n) R :=
  ∏ i, ∏ j ∈ Ioi i, ((X (v j) : MvPolynomial (Slot n) R) - X (v i))

noncomputable def folded {n : ℕ} (f : Equiv.Perm (Fin n)) : MvPolynomial (Slot n) (ZMod (n+1)) :=
  clique (row n) * clique (col f) * (X right-X left)^(n+1)

def sign {n : ℕ} (q : P n) : ZMod (n+1) := ((q.sign : ℤ) : ZMod (n+1))

noncomputable def exp {n : ℕ} (v : Fin (n+2) → Slot n) (q : P n) : Slot n →₀ ℕ :=
  ∑ i, Finsupp.single (v i) (q i).val

theorem clique_terms {n : ℕ} (v : Fin (n+2) → Slot n) :
    (clique v : MvPolynomial (Slot n) (ZMod (n+1))) =
      ∑ q : P n, monomial (exp v q) (sign q) := by
  classical
  rw [clique,←Matrix.det_vandermonde,←Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl
  intro q _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  have prod : ∀ t : Finset (Fin (n+2)), (∏ i ∈ t, X (v i) ^ (q i).val : MvPolynomial (Slot n) (ZMod (n+1))) =
      monomial (∑ i ∈ t, Finsupp.single (v i) (q i).val) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [monomial_zero']
    | @insert i t hi ih =>
      rw [prod_insert hi,sum_insert hi,ih,X_pow_eq_monomial,monomial_mul,one_mul]
  rw [prod,←map_intCast (C : ZMod (n+1) →+* MvPolynomial (Slot n) (ZMod (n+1))), C_mul_monomial,mul_one]
  rfl

theorem at_row {n : ℕ} (q : P n) (v : Slot n) : exp (row n) q v =
    read (q 0).val 0 (q 1).val (fun i => (q i.succ.succ).val) v := by
  rcases v with u | u | u | i <;>
    simp [exp,read,row,Fin.sum_univ_succ,Finsupp.finset_sum_apply,Finsupp.single_apply]

theorem at_col {n : ℕ} (f : Equiv.Perm (Fin n)) (r : P n) (v : Slot n) : exp (col f) r v =
    read 0 (r 0).val (r 1).val (fun i => (r (f.symm i).succ.succ).val) v := by
  rcases v with u | u | u | i <;>
    simp [exp,read,col,Fin.sum_univ_succ,Finsupp.finset_sum_apply,Finsupp.single_apply,Equiv.apply_eq_iff_eq_symm_apply]

noncomputable def powers {n : ℕ} (f : Equiv.Perm (Fin n)) (q r : P n) (v : Slot n) : Slot n →₀ ℕ :=
  exp (row n) q + exp (col f) r + Finsupp.single v (n+1)

theorem powers_iff {n : ℕ} (f : Equiv.Perm (Fin n)) (q r : P n) :
    powers f q r right = target n ↔ compatible f q r := by
  constructor
  · intro h
    have eq (v : Slot n) := congrArg (fun d : Slot n →₀ ℕ => d v) h
    have a := eq left
    have b := eq right
    have c := eq diagonal
    simp [powers,at_row,at_col,target,read,Finsupp.single_apply] at a b c
    refine ⟨a,by omega,c,?_⟩
    intro i
    simpa [powers,at_row,at_col,target,read,Finsupp.single_apply] using eq (offset (f i))
  · rintro ⟨a,b,c,d⟩
    apply Finsupp.ext
    intro v
    rcases v with u | u | u | i
    · simp [powers,at_row,at_col,target,read,Finsupp.single_apply,a]
    · simp [powers,at_row,at_col,target,read,Finsupp.single_apply,b]; omega
    · simp [powers,at_row,at_col,target,read,Finsupp.single_apply,c]
    · simpa [powers,at_row,at_col,target,read,Finsupp.single_apply] using d (f.symm i)

theorem coefficient_side {n : ℕ} (f : Equiv.Perm (Fin n)) (v : Slot n) :
    (clique (row n) * clique (col f) * X v ^ (n+1) : MvPolynomial (Slot n) (ZMod (n+1))).coeff (target n) =
      ∑ q : P n, ∑ r : P n, if powers f q r v = target n then sign q * sign r else 0 := by
  classical
  rw [clique_terms,clique_terms,Finset.sum_mul,Finset.sum_mul,coeff_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.mul_sum,Finset.sum_mul,coeff_sum]
  apply sum_congr rfl
  intro r _
  rw [X_pow_eq_monomial,monomial_mul,monomial_mul,mul_one,coeff_monomial]
  rfl

theorem impossible_left {n : ℕ} (f : Equiv.Perm (Fin n)) (q r : P n) : powers f q r left ≠ target n := by
  intro eq
  have h := congrArg (fun d : Slot n →₀ ℕ => d right) eq
  simp [powers,at_row,at_col,target,read,Finsupp.single_apply] at h
  exact (r 0).isLt.ne h

theorem coefficient_sum {n : ℕ} [Fact (Nat.Prime (n+1))] (f : Equiv.Perm (Fin n)) :
    (folded f).coeff (target n) =
      ∑ q : P n, ∑ r : P n, if powers f q r right = target n then sign q * sign r else 0 := by
  classical
  letI : CharP (MvPolynomial (Slot n) (ZMod (n+1))) (n+1) := ⟨fun k => by
    rw [← C_eq_coe_nat,← C_0,C_inj,CharP.cast_eq_zero_iff (ZMod (n+1)) (n+1)]⟩
  rw [folded,sub_pow_char,mul_sub,coeff_sub,coefficient_side,coefficient_side]
  simp [impossible_left]

end MathPapers.Combinatorics.BKWPrimeFoldedTerms
