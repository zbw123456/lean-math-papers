import MathPapers.Combinatorics.BKWElevenFiveHosts
import MathPapers.Combinatorics.BKWCrownPlusLists

/-! Distinct omissions embed into the crown with six vertices on each shore. -/
namespace MathPapers.Combinatorics.BKWElevenFiveCrown
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWElevenFivePartitions BKWElevenFiveHosts BKWCrownGeneralGraph

def position : Fin 11 → Vertex 5 := ![0,1,2,3,4,6,7,8,9,10,11]

theorem lists : mixedChoosable (host 6) 6 6 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply BKWCubicSubgraph.subgraph (host 6) (graph 5) ⟨position,by unfold Function.Injective; decide⟩
    (facts 6).1 _ (BKWCrownPlusLists.lists (by decide))
  have ok : ∀ e, linked (graph 5) (position ((host 6).first.get e)) (position ((host 6).second.get e)) := by decide
  rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ok e
  · exact BKWVertexGraph.swap _ (ok e)

end MathPapers.Combinatorics.BKWElevenFiveCrown
