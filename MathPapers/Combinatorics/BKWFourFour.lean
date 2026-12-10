import MathPapers.Combinatorics.BKWFourScan
import MathPapers.Combinatorics.BKWFourCoefficient
import MathPapers.Combinatorics.BKWFourLists
import MathPapers.Combinatorics.BKWFourBoundary

/-! The mixed list-total-colouring budgets of BKW Conjecture C on K₄,₄.
The two shores can in fact have lists of four and six colours respectively. -/
namespace MathPapers.Combinatorics.BKWFourFour

open CompleteTotalLists BKWFourPolynomial

theorem key_coefficient : polynomial.coeff target = 576 :=
  BKWFourCoefficient.coefficient_of_scan BKWFourScan.numerical

theorem four_six_five (L M : Fin 4 → Finset ℕ) (N : Fin 4 → Fin 4 → Finset ℕ)
    (hl : ∀ i, 4 ≤ (L i).card) (hm : ∀ j, 6 ≤ (M j).card) (hn : ∀ i j, 5 ≤ (N i j).card) :
    Nonempty (Coloring L M N) :=
  BKWFourLists.sufficient (by rw [key_coefficient]; decide) L M N hl hm hn

theorem conjecture_C_four_four :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 4 4) 6 5 := by
  intro V E hv he
  obtain ⟨w⟩ := four_six_five _ _ _
    (fun i => (by decide : 4 ≤ 6).trans (hv (BKWCompleteBipartite.left 4 i)))
    (fun j => hv (BKWCompleteBipartite.right 4 j)) (fun i j => he (BKWCompleteBipartite.edge i j))
  exact to_totalLegal V E w

theorem sharp_budgets :
    ¬ BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 4 4) 5 5 ∧
    ¬ BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 4 4) 6 4 :=
  ⟨BKWFourBoundary.vertex_floor,BKWFourBoundary.edge_floor⟩

end MathPapers.Combinatorics.BKWFourFour
