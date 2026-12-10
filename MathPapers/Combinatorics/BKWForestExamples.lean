import MathPapers.Combinatorics.BKWForestColoring

namespace MathPapers.Combinatorics.BKWForestExamples

open Finset SimpleGraph BKWCut BKWVariableLists BKWForestLeaves BKWForestColoring

theorem acyclic_of_two_keys {n m : ℕ} (G : Multi n m)
    (small : (univ.image (BKWSevenCycles.key G)).card ≤ 2) : IsForest G := by
  intro v p hp
  have drawn : p.edges.toFinset ⊆ univ.image (BKWSevenCycles.key G) := by
    intro e he
    have inside := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [BKWSevenCycles.graph,SimpleGraph.edgeSet_fromEdgeSet] at inside
    exact inside.1
  have length := p.length_edges ▸ List.toFinset_card_of_nodup hp.edges_nodup
  have upper := (card_le_card drawn).trans small
  have lower := hp.three_le_length
  omega

def emptyRows (n : ℕ) : Multi n 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

example (n : ℕ) : IsForest (emptyRows n) :=
  acyclic_of_two_keys _ (by simp)

example : solve (emptyRows 0) (#v[] : Input 0 ℕ) #v[] = some (#v[],#v[]) := by decide

example : solve (emptyRows 3) #v[[7],[7],[19]] #v[] = some (#v[7,7,19],#v[]) := by decide

def parallelStar : Multi 3 3 := ⟨#v[0,1,1],#v[1,0,2],by decide⟩

example : IsForest parallelStar := acyclic_of_two_keys _ (by decide)

example : Vector.ofFn (BKWForestRank.rank parallelStar) = #v[3,2,1] := by decide

example : solve parallelStar #v[[0,1,2,3],[0,2,4,6],[9]] #v[[0,1,2,3],[0,1,2,3],[0,1,2,3]]
    = some (#v[0,2,9],#v[1,3,0]) := by decide

end MathPapers.Combinatorics.BKWForestExamples
