import MathPapers.Combinatorics.BKWCrownPolynomial

/-! Each contributing five-colour grid has the same magnitude. Its sign is precisely
the row-and-column sign of its normalized idempotent square. -/
namespace MathPapers.Combinatorics.BKWCrownWeights

open Finset Equiv BKWCrownLatin BKWCrownGrid BKWCrownPolynomial BKWLatinBorder

def natural (i : I) : ℤ := i.val

theorem vand_permutation (p : Perm I) :
    vand (fun i => natural (p i)) = (p.sign : ℤ) * 288 := by
  have reindex : Matrix.vandermonde (fun i => natural (p i)) =
      (Matrix.vandermonde natural).submatrix p id := rfl
  change (∏ i : I, ∏ j ∈ Ioi i, (natural (p j)-natural (p i))) = _
  rw [←Matrix.det_vandermonde,reindex,Matrix.det_permute,Matrix.det_vandermonde]
  congr 1

theorem painted_mass (d : Perm I) (a : Idempotent) : masses (paint d a) = 96^6 := by
  have atPerm (p : Perm I) : (∏ i, BKWGridDifference.weight 4 (p i)) = 96 :=
    (Equiv.prod_comp p (BKWGridDifference.weight 4)).trans (by decide)
  have row (i : I) : (∏ j, BKWGridDifference.weight 4 (paint d a (entry i j))) = 96 :=
    atPerm ((rowPerm a.val i).trans d)
  unfold masses
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  change ((∏ j, BKWGridDifference.weight 4 (d j)) *
    ∏ i : I, ∏ j : I, BKWGridDifference.weight 4 (paint d a (entry i j))) = _
  rw [atPerm]
  simp only [row,prod_const,card_univ,Fintype.card_fin]
  decide

def guard (i j : I) : ℤ := if i=j then 1 else natural j-natural i

theorem painted_cross (d : Perm I) (a : Idempotent) : cross (point (paint d a)) = 82944 := by
  have factors (i j : I) :
      (if i=j then 1 else point (paint d a) (right j)-point (paint d a) (left i)) = guard (d i) (d j) := by
    simp [guard,point,paint,left,right,entry,natural,a.property]
  change (∏ i : I, ∏ j : I, (if i=j then 1 else _)) = _
  simp only [factors]
  have atRow (i : I) : (∏ j : I, guard (d i) (d j)) = ∏ j, guard (d i) j := Equiv.prod_comp d _
  simp only [atRow]
  exact (Equiv.prod_comp d (fun i => ∏ j, guard i j)).trans (by decide)

theorem row_vand (d : Perm I) (a : Idempotent) (i : I) :
    vand (fun j => point (paint d a) (entry i j)) = (d.sign : ℤ) * ((rowPerm a.val i).sign : ℤ) * 288 := by
  simpa only [Perm.sign_trans,Units.val_mul] using vand_permutation ((rowPerm a.val i).trans d)

theorem column_vand (d : Perm I) (a : Idempotent) (j : I) :
    vand (fun i => point (paint d a) (column j i)) = (d.sign : ℤ) * ((colPerm a.val j).sign : ℤ) * 288 := by
  simp only [point,paint_column]
  simpa only [Perm.sign_trans,Units.val_mul] using vand_permutation ((colPerm a.val j).trans d)

theorem paint_score (d : Perm I) (a : Idempotent) :
    score (paint d a) = (squareSign a : ℤ) * 24^30 := by
  rw [score,painted_mass,formula,painted_cross]
  simp only [row_vand,column_vand,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    squareSign,BKWLatinSign.sign,Units.val_mul,Units.coe_prod]
  rcases Int.units_eq_one_or d.sign with h | h <;> rw [h] <;> simp only [Units.val_one,Units.val_neg] <;> ring

end MathPapers.Combinatorics.BKWCrownWeights
