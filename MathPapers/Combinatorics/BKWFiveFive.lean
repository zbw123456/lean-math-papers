import MathPapers.Combinatorics.BKWFiveLists
import MathPapers.Combinatorics.BKWFiveFoldedValue
import MathPapers.Combinatorics.BKWSquareBadLists

/-! The mixed budget in BKW Conjecture C on K₅,₅. A graph coefficient is
nonzero because its residue in characteristic five is four. -/
namespace MathPapers.Combinatorics.BKWFiveFive

open BKWFiveGraph BKWFiveNorm BKWFiveFolded BKWFiveOrbit CompleteTotalLists

theorem coefficient_mod_five : ((polynomial.coeff (lift target) : ℤ) : ZMod 5) = 4 :=
  reduce_mod_five.trans BKWFiveFoldedValue.coefficient

theorem coefficient_nonzero : polynomial.coeff (lift target) ≠ 0 := by
  intro zero
  have eq := coefficient_mod_five
  rw [zero] at eq
  exact (by decide : ¬((0 : ℤ) : ZMod 5) = 4) eq

theorem matching_lists (L M : I → Finset ℕ) (N : I → I → Finset ℕ)
    (hl : ∀ i, 6 ≤ (L i).card) (hr : ∀ j, 7 ≤ (M j).card)
    (he : ∀ i j, (if i=j then 5 else 6) ≤ (N i j).card) : Nonempty (Coloring L M N) :=
  BKWFiveLists.local_lists coefficient_nonzero L M N hl hr he

theorem conjecture_C_five_five :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 7 6 := by
  intro V E hv he
  obtain ⟨w⟩ := matching_lists _ _ _
    (fun i => (by decide : 6 ≤ 7).trans (hv (BKWCompleteBipartite.left 5 i)))
    (fun j => hv (BKWCompleteBipartite.right 5 j))
    (fun i j => (show (if i=j then 5 else 6) ≤ 6 by split <;> decide).trans (he (BKWCompleteBipartite.edge i j)))
  exact to_totalLegal V E w

theorem vertex_floor : ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 6 6 := by
  have h := BKWTheoremCCounterexamples.uniform_failure 5 (by decide)
  rwa [BKWCompleteBipartite.maximum] at h

theorem sharp_budgets :
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 6 6 ∧
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 7 5 :=
  ⟨vertex_floor,BKWSquareBadLists.padded_failure (c := 2) (by change 3 ≤ 5; decide)⟩

end MathPapers.Combinatorics.BKWFiveFive
