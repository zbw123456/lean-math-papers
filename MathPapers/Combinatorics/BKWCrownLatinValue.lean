import MathPapers.Combinatorics.BKWCrownLatinExhaustion
import MathPapers.Combinatorics.BKWCrownLatinSign

/-! Exact positive and negative populations for the row-column sign on
idempotent Latin squares of order five. -/
namespace MathPapers.Combinatorics.BKWCrownLatinValue

open BKWCrownLatin BKWCrownCatalogue BKWCrownLatinData BKWCrownLatinExhaustion BKWCrownLatinSign
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem positive_table : (∑ b ∈ listed.toFinset, if score b = 1 then (1 : ℕ) else 0) = 36 := by decide

theorem negative_table : (∑ b ∈ listed.toFinset, if score b = -1 then (1 : ℕ) else 0) = 12 := by decide

theorem positive_card : Fintype.card {a : Idempotent // squareSign a = 1} = 36 := by
  rw [count_sign 1 valid_squares, exhaustive, positive_table]

theorem negative_card : Fintype.card {a : Idempotent // squareSign a = -1} = 12 := by
  rw [count_sign (-1) valid_squares, exhaustive, negative_table]

theorem card : Fintype.card Idempotent = 48 := by
  rw [Fintype.card_congr (equivOfValid valid_squares), Fintype.card_coe, exhaustive]
  decide

theorem signed_count : (∑ a : Idempotent, (squareSign a : ℤ)) = 24 := by
  rw [score_sum (fun u => (u : ℤ)) valid_squares, exhaustive]
  decide

end MathPapers.Combinatorics.BKWCrownLatinValue
