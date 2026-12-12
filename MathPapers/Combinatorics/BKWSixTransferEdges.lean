import MathPapers.Combinatorics.BKWSixCoreSubgraphs

/-! A reversed parallel bundle and an isolated point have empty underlying
2-core. The budget of the isolated point is one. -/
namespace MathPapers.Combinatorics.BKWSixTransferEdges

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleSubgraphs BKWRectangleComponents BKWSectionSevenQuestions BKWNineRestriction
open BKWCoreSets BKWCoreInduced BKWSevenPaint BKWSixSubgraphs BKWForestRank

def sample : Multi 3 3 := ⟨#v[0,1,0],#v[1,0,1],by decide⟩

theorem empty_core : core sample = ∅ := by decide

theorem oriented_bundle : (BKWCoreFringeBudget.bundle sample 0 1).card = 3 ∧
    (BKWCoreFringeBudget.bundle sample 1 0).card = 3 ∧
    (BKWCoreFringeBudget.bundle sample 2 0).card = 0 := by decide

def vertexLists : Input 3 ℕ := #v[[0,1,2,3,4],[1,2,3,4,5],[42]]
def edgeLists : Input 3 ℕ := #v[[0,1,2,3,4,5,6],[1,2,3,4,5,6,7],[2,3,4,5,6,7,8]]

theorem sample_coloring : ∃ w, totalLegal sample vertexLists edgeLists w := by
  apply BKWSixCoreSubgraphs.core_profile sample (by decide) (fun _ => false)
  · unfold simple Function.Injective
    decide
  · unfold twoColor
    decide
  · decide
  · decide
  · decide
  · unfold BKWCoreListProfile.room
    decide

theorem empty_graph : mixedChoosable (BKWCompleteBipartite.graph 0 0) 8 7 := by
  intro V E _ _
  exact ⟨(Vector.ofFn Fin.elim0,Vector.ofFn Fin.elim0),⟨⟨fun i => i.elim0,fun i => i.elim0⟩,
    ⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩⟩

end MathPapers.Combinatorics.BKWSixTransferEdges
