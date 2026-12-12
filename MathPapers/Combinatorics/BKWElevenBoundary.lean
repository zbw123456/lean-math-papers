import MathPapers.Combinatorics.BKWElevenTime

/-! The maximum number of objects is attained by the complete five-by-six graph. -/
namespace MathPapers.Combinatorics.BKWElevenBoundary
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs
set_option maxHeartbeats 1300000
set_option Elab.async false

def complete : Multi 11 30 :=
  ⟨#v[0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4],
   #v[5,6,7,8,9,10,5,6,7,8,9,10,5,6,7,8,9,10,5,6,7,8,9,10,5,6,7,8,9,10], by decide⟩

def side (x : Fin 11) := decide (5≤x.val)

theorem bipartite : twoColor complete univ side := by
  have ends : ∀ e, side (complete.first.get e)≠side (complete.second.get e) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ends e
  · exact (ends e).symm

theorem tight : simple complete ∧ twoColor complete univ side ∧ maxDegree complete=6 ∧ 11+30=41 :=
  ⟨by unfold simple Function.Injective; decide, bipartite, by decide, rfl⟩

theorem lists : mixedChoosable complete 8 7 := by
  have h := BKWElevenLarge.high complete tight.1 side bipartite le_rfl tight.2.2.1.ge
  rwa [tight.2.2.1] at h

end MathPapers.Combinatorics.BKWElevenBoundary
