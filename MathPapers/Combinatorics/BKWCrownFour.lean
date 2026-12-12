import MathPapers.Combinatorics.BKWCrownFourLatin
import MathPapers.Combinatorics.BKWCrownExactPrime
import MathPapers.Combinatorics.BKWCrownGeneralLists

/-! The two even squares give coefficient +48 for the star orientation. -/
namespace MathPapers.Combinatorics.BKWCrownFour

open BKWCrownGeneralPolynomial BKWCrownGeneralGraph BKWSectionSevenQuestions
  BKWSevenChoice BKWCrownGeneralLists

theorem coefficient : (poly 3).coeff (target 3) = 48 := by
  rw [BKWCrownExactPrime.order_four,BKWCrownGeneralCoefficient.excess,
    BKWCrownFourLatin.signed_sum]
  decide

theorem lists : mixedChoosable (graph 3) 4 4 :=
  BKWCrownGeneralEndpoints.realize (BKWCrownGeneralSelection.select (by rw [coefficient]; decide))

theorem list_number : IsLeast {k | totalChoosable (graph 3) k} 4 :=
  sharp_of_lists lists (by decide)

end MathPapers.Combinatorics.BKWCrownFour
