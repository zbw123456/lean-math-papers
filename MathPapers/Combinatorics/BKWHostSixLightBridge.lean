import MathPapers.Combinatorics.BKWHostSixLight
import MathPapers.Combinatorics.BKWHostSixGrid

/-! The lightweight evaluator implements the signed row factors and the
six-branch scan used in the existing coefficient theorem. -/
namespace MathPapers.Combinatorics.BKWHostSixLightBridge

theorem product_eq (l : List Int) : l.prod=BKWHostSixLight.product l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.prod_cons,BKWHostSixLight.product,ih]

theorem weight_eq (d : Nat) (j : Fin 6) : BKWHostSixGrid.weight d j = BKWHostSixLight.weight d j := by
  by_cases h : d ≤ 4
  · have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases ds with rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> rfl
  simp only [BKWHostSixGrid.weight,BKWHostSixLight.weight,if_neg (show d ≠ 0 by omega),
    if_neg (show d ≠ 1 by omega),if_neg (show d ≠ 2 by omega),if_neg (show d ≠ 3 by omega),
    if_neg (show d ≠ 4 by omega)]
  fin_cases j <;> rfl

theorem factor_eq (row : BKWHostSixGrid.Row) (past : List Int) (j : Fin 6) :
    BKWHostSixGrid.factor row past j = BKWHostSixLight.factor row past j := by
  simp only [BKWHostSixGrid.factor,BKWHostSixLight.factor,product_eq,weight_eq]

theorem scan_eq (rs : List BKWHostSixGrid.Row) (past : List Int) :
    BKWHostSixGrid.scan rs past = BKWHostSixLight.scan rs past := by
  induction rs generalizing past with
  | nil => rfl
  | cons row rs ih =>
    simp only [BKWHostSixGrid.scan,BKWHostSixLight.scan,BKWHostSixGrid.foldSix,
      BKWHostSixLight.foldSix,factor_eq,ih]

end MathPapers.Combinatorics.BKWHostSixLightBridge
