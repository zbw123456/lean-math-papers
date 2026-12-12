import MathPapers.Combinatorics.BKWBouquet
import MathPapers.Combinatorics.BKWSmallComponents

/-! Any number of components with at most one branching vertex per
component of the simple support, and arbitrary pendant trees. -/
namespace MathPapers.Combinatorics.BKWBouquetCore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWSmallComponents
variable {n m : ℕ}

def separated (G : Multi n m) := ∀ x, ∃ z∈component G univ x,
  ∀ y∈component G univ x, y≠z → (nbr G univ y).card≤2

theorem components (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : separated G) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWComponentAssembly.mixed
  intro x V E hv he
  let S := component G univ x
  have cap := induced_cap G S
  obtain ⟨z,hz,ok⟩ := bound x
  have low (i) (ne : i≠index S z hz) : (nbr (induced G S) univ i).card≤2 := by
    have out : embed S i≠z := fun eq => ne ((embed S).injective (eq.trans (embed_index S z hz).symm))
    rw [neighbors_size]
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (ok _ (member S i) out)
  exact BKWBouquet.bouquet (induced G S) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) _ low V E
    (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem lift (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : separated (BKWCoreTransfer.graph G)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  have cap := induced_cap G S
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  exact components (induced G S) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) bound V E
    (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

end MathPapers.Combinatorics.BKWBouquetCore
