import MathPapers.Combinatorics.BKWLightGrid
import MathPapers.Combinatorics.BKWGridDifference

/-! The lightweight evaluator implements the signed row factors and the
five-branch scan used in the existing coefficient theorem. -/
namespace MathPapers.Combinatorics.BKWLightGridBridge

theorem product_eq (l : List Int) : l.prod=BKWLightGrid.product l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.prod_cons,BKWLightGrid.product,ih]

theorem weight_eq (d : Nat) (j : Fin 5) : BKWGridDifference.weight d j = BKWLightGrid.weight d j := by
  by_cases two : d=2
  · subst d; fin_cases j <;> rfl
  by_cases three : d=3
  · subst d; fin_cases j <;> rfl
  simp only [BKWGridDifference.weight,BKWLightGrid.weight,if_neg two,if_neg three]
  fin_cases j <;> rfl

theorem factor_eq (row : BKWGridDifference.Row) (past : List Int) (j : Fin 5) :
    BKWGridDifference.factor row past j = BKWLightGrid.factor row past j := by
  simp only [BKWGridDifference.factor,BKWLightGrid.factor,product_eq,weight_eq]

theorem scan_eq (rs : List BKWGridDifference.Row) (past : List Int) :
    BKWGridDifference.scan rs past = BKWLightGrid.scan rs past := by
  induction rs generalizing past with
  | nil => rfl
  | cons row rs ih =>
    simp only [BKWGridDifference.scan,BKWLightGrid.scan,BKWGridDifference.foldFive,
      BKWLightGrid.foldFive,factor_eq,ih]

end MathPapers.Combinatorics.BKWLightGridBridge
