import MathPapers.Combinatorics.BKWPrimeOrbit
import Mathlib.Algebra.MvPolynomial.Rename

/-! For a prime-order cyclic norm the coefficient of a repeated exponent
agrees modulo the prime with the corresponding folded coefficient. -/
namespace MathPapers.Combinatorics.BKWPrimeNorm

open Finset MvPolynomial BKWPrimeOrbit
open scoped BigOperators

abbrev Cell (n : ℕ) (S : Type*) := Fin (n+1) × S

variable {n : ℕ} {S : Type*} [Fintype S]

def plus (k : Fin (n+1)) : Equiv.Perm (Fin (n+1)) where
  toFun i := i+k
  invFun i := i-k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k

def difference (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) where
  toFun k := i-k
  invFun k := i-k
  left_inv k := sub_sub_cancel i k
  right_inv k := sub_sub_cancel i k

def shift (k : Fin (n+1)) : Equiv.Perm (Cell n S) := (plus k).prodCongr (Equiv.refl S)

noncomputable def lift (d : S →₀ ℕ) : Cell n S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => d p.2)

theorem lift_apply (d : S →₀ ℕ) (p : Cell n S) : lift d p = d p.2 :=
  Finsupp.equivFunOnFinite_symm_apply_toFun _ _

theorem lift_injective : Function.Injective (lift (n:=n) (S:=S)) := by
  intro d e h
  ext j
  exact congrArg (fun m : Cell n S →₀ ℕ => m (0,j)) h

noncomputable def norm {R : Type*} [CommRing R] (P : MvPolynomial (Cell n S) R) :=
  ∏ k, rename (shift k) P

theorem exponent_sum (m : Cell n S →₀ ℕ) :
    (∑ k, m.mapDomain (shift k)) = lift (m.mapDomain Prod.snd) := by
  classical
  ext ⟨i,j⟩
  rw [lift_apply,Finsupp.finset_sum_apply]
  simp only [Finsupp.mapDomain_equiv_apply]
  change (∑ k, m (i-k,j)) = _
  rw [show (∑ k, m (i-k,j)) = ∑ k, m (k,j) from Equiv.sum_comp (difference i) (fun k => m (k,j))]
  simp only [Finsupp.mapDomain,Finsupp.sum_apply,Finsupp.single_apply]
  rw [Finsupp.sum_fintype _ _ (by intro x; simp),Fintype.sum_prod_type]
  simp

omit [Fintype S] in
theorem prod_monomials {R : Type*} [CommRing R] (T : Finset (Fin (n+1))) (m : Fin (n+1) → Cell n S →₀ ℕ) (c : Fin (n+1) → R) :
    (∏ k ∈ T, monomial (m k) (c k)) = monomial (∑ k ∈ T, m k) (∏ k ∈ T, c k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert k S fresh ih => simp [fresh,ih,monomial_mul]

theorem coeff_mono [Fact (n+1).Prime] (m : Cell n S →₀ ℕ) (c : ZMod (n+1)) (d : S →₀ ℕ) :
    (norm (monomial m c)).coeff (lift d) = (rename Prod.snd (monomial m c)).coeff d := by
  classical
  simp only [norm,rename_monomial]
  rw [prod_monomials,exponent_sum]
  simp only [prod_const,card_univ,Fintype.card_fin,ZMod.pow_card,
    coeff_monomial,lift_injective.eq_iff]

noncomputable def mixed (P Q : MvPolynomial (Cell n S) (ZMod (n+1))) (b : Word n) :=
  ∏ i, rename (shift i) (if b i then P else Q)

omit [Fintype S] in
theorem mixed_sum (P Q : MvPolynomial (Cell n S) (ZMod (n+1))) :
    norm (P+Q) = ∑ b, mixed P Q b := by
  have one (i : Fin (n+1)) : rename (shift i) (P+Q) = ∑ x : Bool, rename (shift i) (if x then P else Q) := by
    simp [add_comm]
  rw [norm,prod_congr rfl fun i _ => one i]
  exact Fintype.prod_sum _

omit [Fintype S] in
theorem mixed_move (P Q : MvPolynomial (Cell n S) (ZMod (n+1))) (k : Fin (n+1)) (b : Word n) :
    rename (shift k) (mixed P Q b) = mixed P Q (move k b) := by
  rw [mixed,map_prod,mixed,←Equiv.prod_comp (plus k)
    (fun i => rename (shift i) (if move k b i then P else Q))]
  apply prod_congr rfl
  intro i _
  rw [rename_rename]
  have same : (shift k : Cell n S → (Cell n S)) ∘ shift i = shift (plus k i) := by
    funext ⟨j,s⟩
    change (j+i+k,s) = (j+(i+k),s)
    rw [add_assoc]
  rw [same]
  simp [move,plus]

theorem invariant (P : MvPolynomial (Cell n S) (ZMod (n+1))) (d : S →₀ ℕ) (k : Fin (n+1)) :
    (rename (shift k) P).coeff (lift d) = P.coeff (lift d) := by
  have fixed : (lift d).mapDomain (shift k) = lift d := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply,lift_apply,lift_apply]
    rfl
  simpa only [fixed] using coeff_rename_mapDomain (shift k) (shift k).injective P (lift d)

theorem coeff_additive [Fact (n+1).Prime] (P Q : MvPolynomial (Cell n S) (ZMod (n+1))) (d : S →₀ ℕ) :
    (norm (P+Q)).coeff (lift d) = (norm P).coeff (lift d)+(norm Q).coeff (lift d) := by
  rw [mixed_sum,coeff_sum]
  have stable (k : Fin (n+1)) (b : Word n) : (mixed P Q (move k b)).coeff (lift d) = (mixed P Q b).coeff (lift d) := by
    rw [←mixed_move,invariant]
  rw [sum_cyclic (fun b => (mixed P Q b).coeff (lift d)) stable]
  simp [mixed,norm,add_comm]

theorem coeff_fold [Fact (n+1).Prime] (P : MvPolynomial (Cell n S) (ZMod (n+1))) (d : S →₀ ℕ) :
    (norm P).coeff (lift d) = (rename Prod.snd P).coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => exact coeff_mono m c d
  | add P Q hp hq => rw [coeff_additive,map_add,coeff_add,hp,hq]

end MathPapers.Combinatorics.BKWPrimeNorm
