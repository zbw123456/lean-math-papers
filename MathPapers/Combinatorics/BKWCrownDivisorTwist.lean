import MathPapers.Combinatorics.BKWCrownDivisorAction

/-! On every fixed square, permute the fixed columns just on the moving
rows. This changes those rows by the chosen permutation and changes each
column only by a translation of the finite inputs. -/
namespace MathPapers.Combinatorics.BKWCrownDivisorTwist

open Equiv Finset BKWCrownDivisorAction
open scoped Classical
variable {p r : ℕ} [Fact p.Prime]

theorem boundary (s : Fixed p r) (j : Fin r) :
    ∃ b : ZMod p, ∀ i : ZMod p, s.val.val (.inl i) (.inr j) = .inl (i+b) := by
  cases h : s.val.val (.inl 0) (.inr j) with
  | inl b =>
    refine ⟨b,fun i => ?_⟩
    have e := covar s i (.inl 0) (.inr j)
    rw [h] at e
    simpa [shift,add_comm b i] using e
  | inr b =>
    have e := covar s 1 (.inl 0) (.inr j)
    rw [h] at e
    have e' : s.val.val (.inl 1) (.inr j) = .inr b := by simpa [shift] using e
    exact (one_ne_zero (α := ZMod p) (Sum.inl.inj
      ((s.val.property.2.1 _).1 (e'.trans h.symm)))).elim

def columns (σ : Perm (Fin r)) : Perm (Point p r) := sumCongr (Equiv.refl _) σ

def table (σ : Perm (Fin r)) (s : Fixed p r) : Point p r → Point p r → Point p r
  | .inl i, y => s.val.val (.inl i) (columns σ y)
  | .inr i, y => s.val.val (.inr i) y

theorem col_shift (σ : Perm (Fin r)) (s : Fixed p r) (j : Point p r) :
    ∃ t : ZMod p, (fun i => table σ s i j) =
      ((shift t).trans (col s.val j) : Point p r → Point p r) := by
  cases j with
  | inl y =>
    refine ⟨0,?_⟩
    funext x
    cases x <;> simp [table,shift,columns,col]
  | inr y =>
    obtain ⟨b,hb⟩ := boundary s y
    obtain ⟨c,hc⟩ := boundary s (σ y)
    refine ⟨c-b,?_⟩
    funext x
    cases x with
    | inr i => rfl
    | inl i =>
      change s.val.val (.inl i) (.inr (σ y)) = s.val.val (.inl (i+(c-b))) (.inr y)
      rw [hc,hb,add_assoc,sub_add_cancel]

def twisted (σ : Perm (Fin r)) (s : Fixed p r) : Square p r := by
  refine ⟨table σ s,?_,?_,?_⟩
  · rintro (i|i)
    · exact (s.val.property.1 (.inl i)).comp (columns σ).bijective
    · exact s.val.property.1 (.inr i)
  · intro j
    obtain ⟨t,ht⟩ := col_shift σ s j
    rw [ht]
    exact Equiv.bijective _
  · rintro (i|i)
    · exact s.val.property.2.2 (.inl i)
    · exact s.val.property.2.2 (.inr i)

def twist (σ : Perm (Fin r)) (s : Fixed p r) : Fixed p r := by
  refine ⟨twisted σ s,fixed_of _ ?_⟩
  intro t x y
  cases x with
  | inl i =>
    have eq : columns σ (shift t y) = shift t (columns σ y) := by cases y <;> rfl
    change s.val.val (shift t (.inl i)) (columns σ (shift t y)) =
      shift t (s.val.val (.inl i) (columns σ y))
    rw [eq,covar]
  | inr i => exact covar s t (.inr i) y

theorem untwist (σ : Perm (Fin r)) (s : Fixed p r) : twist σ.symm (twist σ s) = s := by
  apply Subtype.ext
  apply Subtype.ext
  funext x y
  cases x with
  | inr i => rfl
  | inl i =>
    change s.val.val (.inl i) (columns σ (columns σ.symm y)) = _
    cases y <;> simp [columns]

def twistEquiv (σ : Perm (Fin r)) : Perm (Fixed p r) where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv := untwist σ
  right_inv := untwist σ.symm

theorem col_sign (odd : 2 < p) (σ : Perm (Fin r)) (s : Fixed p r) (j : Point p r) :
    (col (twist σ s).val j).sign = (col s.val j).sign := by
  obtain ⟨t,ht⟩ := col_shift σ s j
  have eq : col (twist σ s).val j = (shift t).trans (col s.val j) := Equiv.ext (congrFun ht)
  rw [eq,Perm.sign_trans,shift,Perm.sign_sumCongr,BKWCrownFixed.even_translation odd]
  simp

theorem row_sign (σ : Perm (Fin r)) (s : Fixed p r) (i : ZMod p) :
    (row (twist σ s).val (.inl i)).sign = (row s.val (.inl i)).sign * σ.sign := by
  have eq : row (twist σ s).val (.inl i) = (columns σ).trans (row s.val (.inl i)) :=
    Equiv.ext fun _ => rfl
  rw [eq,Perm.sign_trans,columns,Perm.sign_sumCongr]
  simp

theorem sign_twist (odd : 2 < p) (σ : Perm (Fin r)) (s : Fixed p r) :
    parity (twist σ s).val = parity s.val * σ.sign := by
  have right (i : Fin r) : row (twist σ s).val (.inr i) = row s.val (.inr i) :=
    Equiv.ext fun _ => rfl
  have hp : Fact p.Prime := inferInstance
  have modtwo := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  simp only [parity,col_sign odd,Fintype.prod_sum_type,row_sign,right,prod_mul_distrib,
    prod_const,card_univ,ZMod.card]
  rw [Int.units_pow_eq_pow_mod_two σ.sign,modtwo,pow_one]
  have shuffle (a b c d : ℤˣ) : a * σ.sign * b * (c*d) = a*b * (c*d) * σ.sign := by ac_rfl
  exact shuffle _ _ _ _

end MathPapers.Combinatorics.BKWCrownDivisorTwist
