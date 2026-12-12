import MathPapers.Combinatorics.JMSBoundParallel

/-! Juvan–Mohar–Škrekovski Theorem 3.1 for loopless multigraphs without halfedges. -/
namespace MathPapers.Combinatorics.JMSBoundSubcubic
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenChoice BKWCrownEdgeRows
  BKWCoreSets BKWShannon JMSPasteCubic BKWForestBundles BKWCrownNumbers
  BKWCrownNumbersPalette BKWCoreTransfer BKWCoreReduction BKWCrownCoreTransfer
  BKWCrownCoreLeaf BKWCrownSplitFirst CGMNColorGap
variable {n m : ℕ}

theorem core_case (G : Multi n m) (cap : maxDegree G ≤ 3) (non : 0 < n)
    (two : minTwo G univ) (small : Smaller G) : totalChoosable G 5 := by
  by_cases hs : BKWRectangleSubgraphs.simple G
  · by_cases reg : ∀ x, (BKWCut.star G x).card = 3
    · exact cubic G non hs reg small
    push_neg at reg
    obtain ⟨x,hx⟩ := reg
    have := (star_le G x).trans cap
    exact JMSBoundRows.low G cap two small (x := x) (by omega)
  · exact JMSBoundParallel.repeated G cap two small hs

theorem restore (G : Multi n m) (cap : maxDegree G ≤ 3) (ok : totalChoosable (graph G) 5) :
    totalChoosable G 5 := by
  have room : Reserve G 4 := fun x y _ => Nat.lt_succ_of_le ((bundle_le G x y).trans cap)
  exact lift_uniform G (D := 4) (by omega) room ok

theorem below (b : ℕ) : ∀ n m, n+m < b → ∀ G : Multi n m, maxDegree G ≤ 3 → totalChoosable G 5 := by
  induction b with
  | zero => intro n m h; omega
  | succ b ih =>
    intro n m size G cap
    by_cases non : 0 < n
    · by_cases two : minTwo G univ
      · apply core_case G cap non two
        intro A proper
        have := size_lt A proper
        exact ih _ _ (by omega) (select G A) ((JMSBoundRows.select_bound G A).trans cap)
      · have := BKWCrownWitnessCore.smaller G two
        have := size_le (rows G (core G))
        exact restore G cap (ih _ _ (by omega) (graph G) ((max_induced G _).trans cap))
    · have eq : n=0 := by omega
      subst n
      exact lists_mono G (list_min G).1 (by rw [CGMNBipartiteGap.no_vertices]; decide)

theorem subcubic (G : Multi n m) (cap : maxDegree G ≤ 3) : totalChoosable G 5 :=
  below (n+m+1) n m (Nat.lt_succ_self _) G cap

theorem list_number (G : Multi n m) (cap : maxDegree G ≤ 3) : totalListNumber G ≤ 5 :=
  (list_min G).2 (subcubic G cap)

end MathPapers.Combinatorics.JMSBoundSubcubic
