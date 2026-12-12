import MathPapers.Combinatorics.BKWLatinSign

/-! The idempotent Latin squares whose signed count enters the five-crown coefficient. -/
namespace MathPapers.Combinatorics.BKWCrownLatin

abbrev I := Fin 5
abbrev Idempotent := {a : BKWLatinBorder.Latin 4 // ∀ i, a.val i i = i}

noncomputable def squareSign (a : Idempotent) : ℤˣ := BKWLatinSign.sign a.val

end MathPapers.Combinatorics.BKWCrownLatin
