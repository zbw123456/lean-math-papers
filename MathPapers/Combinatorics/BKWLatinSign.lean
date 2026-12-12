import MathPapers.Combinatorics.BKWLatinBorder

/-! For an odd-order square, the sign introduced by normalizing the rows
cancels the sign of the initially unnormalized left border. -/
namespace MathPapers.Combinatorics.BKWLatinSign

open Finset Equiv BKWLatinBorder
open scoped BigOperators

variable {n : ℕ}

noncomputable def sign (a : Latin n) : ℤˣ := (∏ i, (rowPerm a i).sign) * ∏ j, (colPerm a j).sign
noncomputable def interior (a : Bordered n) : ℤˣ := (∏ i : Fin n, (rowPerm a.val i.succ).sign) * ∏ j : Fin n, (colPerm a.val j.succ).sign

theorem sign_with_border (a : Bordered n) : sign a.val = interior a * (firstCol a).val.sign := by
  have row : rowPerm a.val 0 = 1 := Equiv.ext a.property
  unfold sign interior
  rw [Fin.prod_univ_succ (fun i => (rowPerm a.val i).sign),Fin.prod_univ_succ (fun j => (colPerm a.val j).sign),row,map_one,one_mul]
  change _ = _ * (colPerm a.val 0).sign
  ac_rfl

theorem permute_sign (a : Bordered n) (f : Fix n) :
    sign (permute a f).val = sign a.val * f.val.sign^(n+1) := by
  have r (i : I n) : rowPerm (permute a f).val i = rowPerm a.val (f.val i) := Equiv.ext fun _ => rfl
  have c (j : I n) : colPerm (permute a f).val j = f.val.trans (colPerm a.val j) := Equiv.ext fun _ => rfl
  simp only [sign,r,c,Equiv.Perm.sign_trans,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Equiv.prod_comp f.val (fun i => (rowPerm a.val i).sign)]
  ac_rfl

theorem normalize_sign (even : Even n) (a : Bordered n) : sign (normalize a).val.val = interior a := by
  rw [show (normalize a).val = permute a (inverse (firstCol a)) from rfl,permute_sign,sign_with_border]
  change interior a * (firstCol a).val.sign * (Perm.sign (firstCol a).val.symm)^(n+1) = _
  rw [Equiv.Perm.sign_symm]
  obtain ⟨k,hk⟩ := even
  have p (s : ℤˣ) : s^(n+1)=s := by
    rw [hk,←two_mul,pow_succ,pow_mul,Int.units_sq,one_pow,one_mul]
  rw [p,mul_assoc,Int.units_mul_self,mul_one]

theorem signed_sum (n : ℕ) (even : Even n) :
    (∑ a : Bordered n, ((interior a : ℤˣ) : ℤ)) = n.factorial * ∑ r : Reduced n, ((sign r.val.val : ℤˣ) : ℤ) := by
  classical
  rw [←(borderEquiv n).symm.sum_comp (fun a => (interior a : ℤ)),Fintype.sum_prod_type]
  have weight (r : Reduced n) (f : Fix n) : interior (unnormalize r f) = sign r.val.val := by
    rw [←normalize_sign even]
    have h := congrArg Prod.fst ((borderEquiv n).apply_symm_apply (r,f))
    change normalize (unnormalize r f) = r at h
    rw [h]
  change (∑ r : Reduced n, ∑ f : Fix n, ((interior (unnormalize r f) : ℤˣ) : ℤ)) = _
  simp only [weight,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [Fintype.card_congr (fixEquiv n),Fintype.card_perm,Fintype.card_fin]

end MathPapers.Combinatorics.BKWLatinSign
