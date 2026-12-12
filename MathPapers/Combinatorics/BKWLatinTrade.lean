import MathPapers.Combinatorics.BKWLatinRelabel

/-! A column-dependent interchange of the first two rows, followed by
renormalization, gives an explicit sign-reversing involution on a fixed
second-row fibre. -/
namespace MathPapers.Combinatorics.BKWLatinTrade

open Finset Equiv BKWLatinBorder BKWLatinSign BKWLatinRelabel
open scoped BigOperators

abbrev Idx := Fin 7
abbrev P := Perm Idx

structure Trade (q : P) where
  symbols : P
  columns : P
  rows : Idx → P
  tailRows : Perm (Fin 5)
  first : ∀ j, (rows j 0=0 ∧ symbols (columns j)=j) ∨ (rows j 0=1 ∧ symbols (q (columns j))=j)
  second : ∀ j, (rows j 1=0 ∧ symbols (columns j)=q j) ∨ (rows j 1=1 ∧ symbols (q (columns j))=q j)
  tail : ∀ i j, rows j i.succ.succ = (tailRows i).succ.succ
  col_zero : columns 0 = 0
  fixed_col : ∀ i, symbols (rows 0 i)=i
  undo_symbol : ∀ x, symbols (symbols x) = x
  undo_col : ∀ j, columns (columns j) = j
  undo_row : ∀ i j, rows (columns j) (rows j i) = i
  parity : (columns.sign*symbols.sign)^5 * symbols.sign^7 * (∏ j, (rows j).sign) = -1

variable {q : P}

def table (t : Trade q) (r : Fiber q) (i j : Idx) := t.symbols (r.val.val.val.val (t.rows j i) (t.columns j))

theorem read_zero (r : Fiber q) (j : Idx) : r.val.val.val.val 0 j=j := r.val.val.property j

theorem read_one (r : Fiber q) (j : Idx) : r.val.val.val.val 1 j=q j := DFunLike.congr_fun r.property j

theorem table_zero (t : Trade q) (r : Fiber q) (j : Idx) : table t r 0 j = j := by
  unfold table
  rcases t.first j with ⟨eq,h⟩|⟨eq,h⟩
  · rwa [eq,read_zero]
  · rwa [eq,read_one]

theorem table_one (t : Trade q) (r : Fiber q) (j : Idx) : table t r 1 j = q j := by
  unfold table
  rcases t.second j with ⟨eq,h⟩|⟨eq,h⟩
  · rwa [eq,read_zero]
  · rwa [eq,read_one]

noncomputable def transformed (t : Trade q) (r : Fiber q) : Fiber q := by
  have rows (i : Idx) : Function.Bijective (table t r i) := by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i
    · rw [show table t r 0 = id from funext (table_zero t r)]; exact Function.bijective_id
    · rw [show (0 : Fin 6).succ = (1:Idx) from rfl,show table t r 1 = q from funext (table_one t r)]; exact q.bijective
    · change Function.Bijective (fun z => t.symbols (r.val.val.val.val (t.rows z j.succ.succ) (t.columns z)))
      simp only [t.tail]
      exact t.symbols.bijective.comp ((r.val.val.val.property.1 _).comp t.columns.bijective)
  have cols (j : Idx) : Function.Bijective (fun i => table t r i j) :=
    t.symbols.bijective.comp ((r.val.val.val.property.2 _).comp (t.rows j).bijective)
  let a : Latin 6 := ⟨table t r,rows,cols⟩
  let b : Bordered 6 := ⟨a,table_zero t r⟩
  have border (i : Idx) : b.val.val i 0=i := by
    change t.symbols (r.val.val.val.val (t.rows 0 i) (t.columns 0))=i
    rw [t.col_zero,r.val.property,t.fixed_col]
  exact ⟨⟨b,border⟩,Equiv.ext (table_one t r)⟩

theorem twice (t : Trade q) (r : Fiber q) : transformed t (transformed t r) = r := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i j
  change t.symbols (t.symbols (r.val.val.val.val (t.rows (t.columns j) (t.rows j i)) (t.columns (t.columns j)))) = _
  rw [t.undo_symbol,t.undo_row,t.undo_col]

noncomputable def involution (t : Trade q) : Fiber q ≃ Fiber q where
  toFun := transformed t
  invFun := transformed t
  left_inv := twice t
  right_inv := twice t

theorem flips (t : Trade q) (r : Fiber q) : sign (transformed t r).val.val.val = -sign r.val.val.val := by
  let a := r.val.val.val
  let b := (transformed t r).val.val.val
  have rz : rowPerm b 0 = rowPerm a 0 := Equiv.ext fun j => (table_zero t r j).trans (read_zero r j).symm
  have ro : rowPerm b 1 = rowPerm a 1 := (transformed t r).property.trans r.property.symm
  have rs (i : Fin 5) : rowPerm b i.succ.succ = (t.columns.trans (rowPerm a (t.tailRows i).succ.succ)).trans t.symbols := by
    apply Equiv.ext
    intro j
    change t.symbols (a.val (t.rows j i.succ.succ) (t.columns j))=t.symbols (a.val (t.tailRows i).succ.succ (t.columns j))
    rw [t.tail]
  have cs (j : Idx) : colPerm b j = ((t.rows j).trans (colPerm a (t.columns j))).trans t.symbols := Equiv.ext fun _ => rfl
  have tail : (∏ i : Fin 5, (rowPerm b i.succ.succ).sign) = (∏ i : Fin 5, (rowPerm a i.succ.succ).sign) * (t.columns.sign * t.symbols.sign)^5 := by
    simp only [rs,Equiv.Perm.sign_trans,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin,mul_pow]
    rw [Equiv.prod_comp t.tailRows (fun i => (rowPerm a i.succ.succ).sign)]
    ac_rfl
  have cols : (∏ j, (colPerm b j).sign) = (∏ j, (colPerm a j).sign) * t.symbols.sign^7 * ∏ j, (t.rows j).sign := by
    simp only [cs,Equiv.Perm.sign_trans,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin]
    rw [Equiv.prod_comp t.columns (fun j => (colPerm a j).sign)]
    simp [Idx,I,mul_left_comm,mul_comm,mul_assoc]
  have rows : (∏ i, (rowPerm b i).sign) = (∏ i, (rowPerm a i).sign) * (t.columns.sign*t.symbols.sign)^5 := by
    rw [Fin.prod_univ_succ (fun i => (rowPerm b i).sign),Fin.prod_univ_succ (fun i => (rowPerm a i).sign)]
    rw [Fin.prod_univ_succ (fun i => (rowPerm b i.succ).sign),Fin.prod_univ_succ (fun i => (rowPerm a i.succ).sign)]
    rw [rz,show (0:Fin 6).succ=(1:Idx) from rfl,ro,tail]
    simp only [mul_assoc]
  change sign b = -sign a
  unfold sign
  rw [rows,cols]
  calc
    _ = ((∏ i, (rowPerm a i).sign) * ∏ j, (colPerm a j).sign) *
      ((t.columns.sign*t.symbols.sign)^5 * t.symbols.sign^7 * ∏ j, (t.rows j).sign) := by ac_rfl
    _ = _ := by rw [t.parity,mul_neg_one]

theorem vanishes (t : Trade q) : fiberSum q = 0 := by
  have h := (involution t).sum_comp (fun r : Fiber q => ((sign r.val.val.val : ℤˣ) : ℤ))
  change (∑ r : Fiber q, (sign (transformed t r).val.val.val : ℤ)) = fiberSum q at h
  simp only [flips,Units.val_neg,Finset.sum_neg_distrib] at h
  change -(fiberSum q) = fiberSum q at h
  omega

end MathPapers.Combinatorics.BKWLatinTrade
