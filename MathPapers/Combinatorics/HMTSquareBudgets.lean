import MathPapers.Combinatorics.HMTLayerOrders
import MathPapers.Combinatorics.HMTSquareWitness

/-! Exact mixed-list budgets from the fixed-palette count and the
recursive and seven-triple obstructions. Edges have degree-size lists. -/
namespace MathPapers.Combinatorics.HMTSquareBudgets
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWRegularLists
open BKWCompleteBipartite BKWSectionSevenQuestions HMTTheoremTwo HMTTheoremThree HMTLayerOrders
variable {n m t k v : ℕ}

theorem order_suffices (G : Multi n m) (bp : ∃ s, twoColor G univ s) (h : n < leastOrder k) :
    vertexChoosable G k := by
  by_contra bad
  exact (not_le_of_gt h) (minimum (show badOrder n k from ⟨m,G,bp,bad⟩))

theorem square_upper (h : t+t < leastOrder k) : mixedChoosable (graph t t) (t+k) t :=
  (regular_iff _ degree (bipartite ..)).2 (order_suffices _ (bipartite ..) h)

theorem exact_budget (positive : 0 < k) (under : t+t < leastOrder k)
    (fails : ¬mixedChoosable (graph t t) (t+(k-1)) t) :
    mixedChoosable (graph t t) v t ↔ t+k ≤ v := by
  constructor
  · intro ok
    by_contra! less
    exact fails (ERTSevenTriples.vertex_budget_mono _ ok (by omega))
  · exact ERTSevenTriples.vertex_budget_mono _ (square_upper under)

theorem four_exact (low : 7 ≤ t) (high : t ≤ 12) : mixedChoosable (graph t t) v t ↔ t+4 ≤ v := by
  apply exact_budget (by decide : 0<4) (by have := four_lower; omega)
  intro ok
  obtain ⟨hv,he,bad⟩ := ERTSevenTriples.total_obstruction low
  exact bad (ok _ _ (fun x => (hv x).ge) (fun e => (he e).ge))

theorem five_exact (low : 20 ≤ t) (high : t ≤ 23) : mixedChoosable (graph t t) v t ↔ t+5 ≤ v :=
  exact_budget (by decide : 0<5) (by have := five_lower; omega) (HMTSquareWitness.four_surplus low)

theorem order_intervals : (25 ≤ leastOrder 4 ∧ leastOrder 4 ≤ 40) ∧
    (47 ≤ leastOrder 5 ∧ leastOrder 5 ≤ 102) ∧ (89 ≤ leastOrder 6 ∧ leastOrder 6 ≤ 304) := by
  have five := theorem_3 5 (by decide)
  change leastOrder 5 ≤ 5*leastOrder 3+32 at five
  rw [least_three] at five
  exact ⟨⟨four_lower,HMTCorollaryThree.corollary_3_1.1⟩,⟨five_lower,five⟩,⟨six_lower,HMTCorollaryThree.corollary_3_1.2⟩⟩

example : mixedChoosable (graph 12 12) 16 12 := four_exact (by decide) (by decide) |>.2 le_rfl
example : ¬mixedChoosable (graph 12 12) 15 12 := fun h => (by decide : ¬12+4≤15) ((four_exact (by decide) (by decide)).1 h)
example : mixedChoosable (graph 23 23) 28 23 := five_exact (by decide) (by decide) |>.2 le_rfl
example : ¬mixedChoosable (graph 20 20) 24 20 := HMTSquareWitness.four_surplus (by decide)

end MathPapers.Combinatorics.HMTSquareBudgets
