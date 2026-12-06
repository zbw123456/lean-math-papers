import MathPapers.Combinatorics.CauchyDavenportPolynomial

/-!
# Cauchy–Davenport as stated in Alon (1999), Theorem 3.2

Source: https://www.tau.ac.il/~nogaa/PDFS/null2.pdf, author manuscript pp. 4–5.
This module exposes the local reconstruction of Alon's polynomial argument.
The underlying proof uses the Combinatorial Nullstellensatz, with no imported sumset bound.
The dense-set and nonsaturated corollaries below expose useful interfaces.
-/

open scoped Pointwise

namespace MathPapers.Combinatorics

/-- Alon (1999), Theorem 3.2: the public interface to the polynomial proof. -/
theorem cauchy_davenport {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card :=
  Alon.cauchy_davenport_polynomial hp A B hA hB

/-- When the cardinality lower bound does not exceed `p`, the minimum disappears. -/
theorem sumset_card_ge {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) (hsize : A.card + B.card - 1 ≤ p) :
    A.card + B.card - 1 ≤ (A + B).card := by
  simpa only [min_eq_right hsize] using cauchy_davenport hp A B hA hB

/-- The dense case at the start of Alon's proof, obtained directly by pigeonhole. -/
theorem sumset_eq_univ_of_card_sum_gt {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (hsize : p < A.card + B.card) : A + B = Finset.univ :=
  Alon.dense_sumset_eq_univ A B hsize

end MathPapers.Combinatorics
