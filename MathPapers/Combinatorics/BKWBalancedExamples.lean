import MathPapers.Combinatorics.BKWBalancedOrder
import MathPapers.Combinatorics.BKWThinRectangles

namespace MathPapers.Combinatorics.BKWBalancedExamples

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleRestriction BKWRectangleSubgraphs BKWSectionSevenQuestions BKWBalancedSubgraphs

-- The first and the third endpoint rows are reversed in their square cells.
def corner : Multi 4 3 := ⟨#v[2,0,3],#v[0,3,1],by decide⟩

def cornerLayout : Layout corner Unit 3 3 where
  vertex :=
    ⟨fun x => ((), (#v[Sum.inl 0, .inl 1, .inr 0, .inr 1] :
      Vector (Fin 3 ⊕ Fin 3) 4).get x), by unfold Function.Injective; decide⟩
  edge :=
    ⟨fun e => ((), (#v[(0,0),(0,1),(1,1)] : Vector (Fin 3 × Fin 3) 3).get e),
      by unfold Function.Injective; decide⟩
  ends := by decide

example : ∃ w, totalLegal corner #v[[2,3,4],[1,3,4,6],[1,2,3,4,5],[2,3,4,5,6]]
    #v[[0,1,3],[0,2,3,5],[0,3,4]] w :=
  three_profile corner cornerLayout _ _ (by decide) (by decide)

-- Delete (0,3) from K₃,₃ and attach one leaf at 0. Both original
-- shores still have three vertices in the core; the whole graph has seven.
def puncturedWithLeaf : Multi 7 9 :=
  ⟨#v[4,0,1,4,1,2,2,5,6],#v[0,5,3,1,5,3,4,2,0],by decide⟩

theorem punctured_leaf_mixed : mixedChoosable puncturedWithLeaf 5 4 := by
  apply BKWCoreTransfer.lift_mixed (D := 3) _ (by decide)
  change mixedChoosable (BKWCoreInduced.induced _ _) 5 4
  have hc : BKWCoreSets.core puncturedWithLeaf = ({0,1,2,3,4,5} : Finset (Fin 7)) := by decide
  rw [hc]
  let H := BKWCoreInduced.induced puncturedWithLeaf ({0,1,2,3,4,5} : Finset (Fin 7))
  let s := fun x : Fin 6 => decide (3 ≤ x.val)
  let label := fun _ : Fin 6 => ()
  let P : Layout H Unit 3 3 := shoreLayout label s H
    (by unfold simple Function.Injective; decide) (by unfold twoColor; decide)
    (fun _ => rfl) (by rintro ⟨⟩; decide) (by rintro ⟨⟩; decide)
  exact pullback_uniform H P BKWThreeThree.five_four

-- At width three and height five the two shores can have different budgets.
example (V : Input (3+5) ℕ) (E : Input (3*5) ℕ)
    (l : ∀ i, 6 ≤ (V.get (BKWCompleteBipartite.left 5 i)).toFinset.card)
    (r : ∀ j, 7 ≤ (V.get (BKWCompleteBipartite.right 3 j)).toFinset.card)
    (e : ∀ k, 5 ≤ (E.get k).toFinset.card) :
    ∃ z, BKWLocalShore.solve (BKWCompleteBipartite.graph 3 5) (BKWThinRectangles.side 3 5) V E = some z ∧
      totalLegal (BKWCompleteBipartite.graph 3 5) V E z :=
  BKWThinRectangles.rectangle V E l r e

example : mixedChoosable (BKWCompleteBipartite.graph 0 0) 2 0 :=
  BKWThinRectangles.mixed (by decide) (by decide)

example : ¬mixedChoosable (BKWCompleteBipartite.graph 3 3) 5 3 :=
  BKWThreeThree.sharp_budgets.2

end MathPapers.Combinatorics.BKWBalancedExamples
