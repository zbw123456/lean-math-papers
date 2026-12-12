import MathPapers.Combinatorics.BKWFiveOrbit

/-! A fivefold cyclic norm followed by invariant coefficient extraction
agrees in characteristic five with identifying the five variables of each orbit. -/
namespace MathPapers.Combinatorics.BKWFiveNorm

open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded
open scoped BigOperators

abbrev Cell := I × Slot

def plus (k : I) : Equiv.Perm I where
  toFun i := i+k
  invFun i := i-k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k

def difference (i : I) : Equiv.Perm I where
  toFun k := i-k
  invFun k := i-k
  left_inv k := sub_sub_cancel i k
  right_inv k := sub_sub_cancel i k

def shift (k : I) : Equiv.Perm Cell := (plus k).prodCongr (Equiv.refl Slot)

noncomputable def lift (d : Slot →₀ ℕ) : Cell →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => d p.2)

theorem lift_apply (d : Slot →₀ ℕ) (p : Cell) : lift d p = d p.2 :=
  Finsupp.equivFunOnFinite_symm_apply_toFun _ _

theorem lift_injective : Function.Injective lift := by
  intro d e h
  ext j
  exact congrArg (fun m : Cell →₀ ℕ => m (0,j)) h

noncomputable def norm {R : Type*} [CommRing R] (P : MvPolynomial Cell R) :=
  ∏ k, rename (shift k) P

theorem exponent_sum (m : Cell →₀ ℕ) :
    (∑ k, m.mapDomain (shift k)) = lift (m.mapDomain Prod.snd) := by
  ext ⟨i,j⟩
  rw [lift_apply,Finsupp.finset_sum_apply]
  simp only [Finsupp.mapDomain_equiv_apply]
  change (∑ k, m (i-k,j)) = _
  rw [show (∑ k, m (i-k,j)) = ∑ k, m (k,j) from Equiv.sum_comp (difference i) (fun k => m (k,j))]
  simp only [Finsupp.mapDomain,Finsupp.sum_apply,Finsupp.single_apply]
  rw [Finsupp.sum_fintype _ _ (by intro x; simp),Fintype.sum_prod_type]
  simp

theorem prod_monomials {R : Type*} [CommRing R] (S : Finset I) (m : I → Cell →₀ ℕ) (c : I → R) :
    (∏ k ∈ S, monomial (m k) (c k)) = monomial (∑ k ∈ S, m k) (∏ k ∈ S, c k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S fresh ih => simp [fresh,ih,monomial_mul]

theorem coeff_mono (m : Cell →₀ ℕ) (c : ZMod 5) (d : Slot →₀ ℕ) :
    (norm (monomial m c)).coeff (lift d) = (rename Prod.snd (monomial m c)).coeff d := by
  simp only [norm,rename_monomial]
  rw [prod_monomials,exponent_sum]
  simp only [prod_const,card_univ,Fintype.card_fin,show c^5=c from (by decide : ∀ a : ZMod 5, a^5=a) c,
    coeff_monomial,lift_injective.eq_iff]

noncomputable def mixed (P Q : MvPolynomial Cell (ZMod 5)) (b : Word) :=
  ∏ i, rename (shift i) (if b i then P else Q)

theorem mixed_sum (P Q : MvPolynomial Cell (ZMod 5)) :
    norm (P+Q) = ∑ b, mixed P Q b := by
  have one (i : I) : rename (shift i) (P+Q) = ∑ x : Bool, rename (shift i) (if x then P else Q) := by
    simp [add_comm]
  rw [norm,prod_congr rfl fun i _ => one i]
  exact Fintype.prod_sum _

theorem mixed_move (P Q : MvPolynomial Cell (ZMod 5)) (k : I) (b : Word) :
    rename (shift k) (mixed P Q b) = mixed P Q (move k b) := by
  rw [mixed,map_prod,mixed,←Equiv.prod_comp (plus k)
    (fun i => rename (shift i) (if move k b i then P else Q))]
  apply prod_congr rfl
  intro i _
  rw [rename_rename]
  have same : (shift k : Cell → Cell) ∘ shift i = shift (plus k i) := by
    funext ⟨j,s⟩
    change (j+i+k,s) = (j+(i+k),s)
    rw [add_assoc]
  rw [same]
  simp [move,plus]

theorem invariant (P : MvPolynomial Cell (ZMod 5)) (d : Slot →₀ ℕ) (k : I) :
    (rename (shift k) P).coeff (lift d) = P.coeff (lift d) := by
  have fixed : (lift d).mapDomain (shift k) = lift d := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply,lift_apply,lift_apply]
    rfl
  simpa only [fixed] using coeff_rename_mapDomain (shift k) (shift k).injective P (lift d)

theorem coeff_additive (P Q : MvPolynomial Cell (ZMod 5)) (d : Slot →₀ ℕ) :
    (norm (P+Q)).coeff (lift d) = (norm P).coeff (lift d)+(norm Q).coeff (lift d) := by
  rw [mixed_sum,coeff_sum]
  have stable (k : I) (b : Word) : (mixed P Q (move k b)).coeff (lift d) = (mixed P Q b).coeff (lift d) := by
    rw [←mixed_move,invariant]
  rw [sum_cyclic (fun b => (mixed P Q b).coeff (lift d)) stable]
  simp [mixed,norm,add_comm]

theorem coeff_fold (P : MvPolynomial Cell (ZMod 5)) (d : Slot →₀ ℕ) :
    (norm P).coeff (lift d) = (rename Prod.snd P).coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => exact coeff_mono m c d
  | add P Q hp hq => rw [coeff_additive,map_add,coeff_add,hp,hq]

end MathPapers.Combinatorics.BKWFiveNorm
