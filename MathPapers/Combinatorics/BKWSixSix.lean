import MathPapers.Combinatorics.BKWSquareSixConditional
import MathPapers.Combinatorics.BKWLatinSevenValue

/-! A nonzero integer graph coefficient gives arbitrary mixed total lists
on the balanced six-by-six complete bipartite graph. -/
namespace MathPapers.Combinatorics.BKWSixSix

open Finset BKWSquareSixPolynomial BKWLatinSixReduction BKWSquareSixBorder
open BKWLatinBorder BKWLatinSign CompleteTotalLists
open scoped BigOperators

theorem reduced_excess : (∑ a : Reduced 6, (sign a.val.val : ℤ)) = 276480 := by
  rw [reduced_sum,shift_sum,BKWLatinSevenValue.signed_count]
  decide

theorem coefficient : polynomial.coeff target = 199065600 :=
  BKWSquareSixConditional.coefficient_of_count BKWLatinSevenValue.signed_count

theorem side_lists (L M : Side → Finset ℕ) (N : Side → Side → Finset ℕ)
    (left : ∀ i, 6 ≤ (L i).card) (right : ∀ j, 8 ≤ (M j).card)
    (edges : ∀ i j, 7 ≤ (N i j).card) : Nonempty (Coloring L M N) :=
  BKWSquareSixLists.local_lists (ne_of_eq_of_ne coefficient (by decide)) L M N left right edges

theorem other_side_lists (L M : Side → Finset ℕ) (N : Side → Side → Finset ℕ)
    (left : ∀ i, 8 ≤ (L i).card) (right : ∀ j, 6 ≤ (M j).card)
    (edges : ∀ i j, 7 ≤ (N i j).card) : Nonempty (Coloring L M N) := by
  obtain ⟨w⟩ := side_lists M L (fun j i => N i j) right left (fun j i => edges i j)
  exact ⟨⟨w.b,w.l,fun i j => w.e j i,w.bm,w.lm,fun i j => w.em j i,
    fun i j => (w.across j i).symm,fun i j => w.atRight j i,fun i j => w.atLeft j i,
    w.inColumn,w.inRow⟩⟩

theorem conjecture_C_six_six :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 7 :=
  BKWSquareSixConditional.mixed_of_nonzero (ne_of_eq_of_ne coefficient (by decide))

theorem sharp_budgets :
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 7 7 ∧
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 6 :=
  BKWSquareSixConditional.sharp_budgets

example : Nonempty (Coloring (fun _ : Fin 6 => Finset.range 6)
    (fun _ : Fin 6 => Finset.range 8) (fun _ _ => Finset.range 7)) :=
  side_lists _ _ _ (by simp) (by simp) (by simp)

end MathPapers.Combinatorics.BKWSixSix
