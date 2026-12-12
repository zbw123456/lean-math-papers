import MathPapers.Combinatorics.BKWCrownGeneralPolynomial

/-! Every nonzero term has the same magnitude. The relabelling of the
symbols contributes one copy of its sign per star, in matched pairs. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralWeights

open Finset Equiv BKWCrownTransport BKWCrownGeneralGrid BKWCrownGeneralPolynomial
  BKWCrownGeneralMoment BKWLatinBorder

variable {n : ℕ}

noncomputable def mass (n : ℕ) : ℤ := ∏ i : Fin (n+1), weight i

def guard (i j : Fin (n+1)) : ℤ := if i=j then 1 else natural j-natural i

def links (n : ℕ) : ℤ := ∏ i : Fin (n+1), ∏ j : Fin (n+1), guard i j

noncomputable def scale (n : ℕ) : ℤ :=
  (mass n * (mass n)^(n+1)) * (lead n ^ (n+1) * lead n ^ (n+1)) * links n

theorem scale_ne_zero (n : ℕ) : scale n ≠ 0 := by
  have hm : mass n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => weight_ne_zero i
  have hg (i j : Fin (n+1)) : guard i j ≠ 0 := by
    unfold guard
    split_ifs with h
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (natural_injective.ne (Ne.symm h))
  have hl : links n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => hg i j
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hm))
    (mul_ne_zero (pow_ne_zero _ (lead_ne_zero n)) (pow_ne_zero _ (lead_ne_zero n)))) hl

theorem vand_permutation (p : Perm (Fin (n+1))) :
    vand (fun i => natural (p i)) = (p.sign : ℤ) * lead n := by
  have reindex : Matrix.vandermonde (fun i => natural (p i)) =
      (Matrix.vandermonde natural).submatrix p id := rfl
  rw [vand, ← Matrix.det_vandermonde, reindex, Matrix.det_permute]
  rfl

theorem painted_mass (d : Perm (Fin (n+1))) (a : Idempotent n) :
    masses (paint d a) = mass n * (mass n)^(n+1) := by
  have row (i : Fin (n+1)) : (∏ j, weight (paint d a (entry i j))) = mass n :=
    Equiv.prod_comp ((rowPerm a.val i).trans d) weight
  unfold masses
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  change ((∏ j, weight (d j)) *
    ∏ i : Fin (n+1), ∏ j : Fin (n+1), weight (paint d a (entry i j))) = _
  rw [Equiv.prod_comp d weight]
  simp only [row,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem painted_cross (d : Perm (Fin (n+1))) (a : Idempotent n) :
    cross (point (paint d a)) = links n := by
  have factors (i j : Fin (n+1)) :
      (if i=j then 1 else point (paint d a) (right j)-point (paint d a) (left i)) = guard (d i) (d j) := by
    simp [guard,point,paint,left,right,entry,natural,a.property]
  unfold cross
  simp only [factors]
  have atRow (i : Fin (n+1)) : (∏ j, guard (d i) (d j)) = ∏ j, guard (d i) j := Equiv.prod_comp d _
  simp only [atRow]
  exact Equiv.prod_comp d (fun i => ∏ j, guard i j)

theorem row_vand (d : Perm (Fin (n+1))) (a : Idempotent n) (i : Fin (n+1)) :
    vand (fun j => point (paint d a) (entry i j)) = (d.sign : ℤ) * ((rowPerm a.val i).sign : ℤ) * lead n := by
  simpa only [Perm.sign_trans,Units.val_mul] using vand_permutation ((rowPerm a.val i).trans d)

theorem column_vand (d : Perm (Fin (n+1))) (a : Idempotent n) (j : Fin (n+1)) :
    vand (fun i => point (paint d a) (column j i)) = (d.sign : ℤ) * ((colPerm a.val j).sign : ℤ) * lead n := by
  simp only [point,paint_column]
  simpa only [Perm.sign_trans,Units.val_mul] using vand_permutation ((colPerm a.val j).trans d)

theorem paint_score (d : Perm (Fin (n+1))) (a : Idempotent n) :
    score (paint d a) = (BKWLatinSign.sign a.val : ℤ) * scale n := by
  have h : (d.sign : ℤ) ^ (n+1) * (d.sign : ℤ) ^ (n+1) = 1 := by
    rw [← mul_pow, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_pow]
  rw [score,painted_mass,formula,painted_cross]
  simp only [row_vand,column_vand,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    BKWLatinSign.sign,Units.val_mul,Units.coe_prod,scale]
  apply Eq.trans _ (one_mul _)
  rw [←h]
  ring

end MathPapers.Combinatorics.BKWCrownGeneralWeights
