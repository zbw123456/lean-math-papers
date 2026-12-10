import MathPapers.Combinatorics.BKWEdgePaletteRestrict
import MathPapers.Combinatorics.BKWEdgePaletteMaximum

namespace MathPapers.Combinatorics.BKWEdgePaletteExamples
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWEdgePalette BKWEdgePaletteCommon

def fork : Multi 3 2 := ⟨#v[0,2],#v[1,0],by decide⟩
def branchSide (x : Fin 3) := decide (x ≠ 0)
def vertexLists : Input 3 ℕ := #v[[0,1,2,4],[4,8],[4,9]]
def edgeLists : Input 2 ℕ := #v[[0,1,2],[3,4,5,6]]

example : excluded fork edgeLists 0 = ({0,1,2} : Finset ℕ) := by decide

example : Disjoint ((edgeLists.get 0).toFinset) ((edgeLists.get 1).toFinset) := by decide

example : (vertexLists.get 0).toFinset ⊆ (edgeLists.get 0).toFinset ∪ (edgeLists.get 1).toFinset := by decide

theorem fork_colored : ∃ w, BKWEdgePalette.solve fork branchSide vertexLists edgeLists = some w ∧
    totalLegal fork vertexLists edgeLists w := by
  apply BKWEdgePalette.solve_correct
  · unfold twoColor; decide
  · intro x hx
    have eq : x=0 := by simpa [branchSide] using hx
    subst x; exact ⟨4,by decide,by decide⟩
  · decide
  · decide

example : BKWEdgePalette.solve fork branchSide vertexLists edgeLists = some (#v[4,8,9],#v[0,3]) := by decide

def doubleRow : Multi 3 2 := ⟨#v[0,1],#v[1,0],by decide⟩
def doubleV : Input 3 ℕ := #v[[0,1,2,3],[2,4,5,6],[9,9,10,11,12]]
def doubleE : Input 2 ℕ := #v[[0,1,2],[0,2,1,2]]

theorem parallel_colored : ∃ w, BKWEdgePaletteCommon.solve doubleRow doubleV doubleE = some w ∧
    totalLegal doubleRow doubleV doubleE w := by
  apply common_palette doubleRow doubleV doubleE {0,1,2} (D := 2) (by decide)
    ⟨fun i => decide (i=1),by unfold twoColor; decide⟩ <;> decide

theorem parallel_restricted : ∃ w, BKWEdgePaletteRestrict.solve doubleRow doubleV doubleE {0,1,2} = some w ∧
    totalLegal doubleRow doubleV doubleE w ∧ ∀ e, w.2.get e ∈ ({0,1,2} : Finset ℕ) := by
  apply BKWEdgePaletteRestrict.common_edges doubleRow doubleV doubleE {0,1,2} (D := 2) (by decide)
    ⟨fun i => decide (i=1),by unfold twoColor; decide⟩ <;> decide

def empty : Multi 0 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

example : BKWEdgePaletteCommon.solve empty (#v[] : Input 0 ℕ) #v[] = some (#v[],#v[]) := by decide

-- A unique degree-four vertex with four different neighbours. Parallel rows are away from it.
def remoteDouble : Multi 6 6 := ⟨#v[0,0,0,0,1,5],#v[1,2,3,4,5,1],by decide⟩

example : BKWShannon.maxDegree remoteDouble = 4 := by decide

example : remoteDouble.first.get 4 = remoteDouble.second.get 5 ∧ remoteDouble.second.get 4 = remoteDouble.first.get 5 := by decide

theorem remote_double_mixed : BKWSectionSevenQuestions.mixedChoosable remoteDouble 6 5 := by
  apply BKWEdgePaletteMaximum.unique_maximum remoteDouble 0
    ⟨fun i => decide (i ≠ 0 ∧ i ≠ 5),by unfold twoColor; decide⟩
  · decide
  · change ∀ ⦃a : Fin 6⦄, a ∈ star remoteDouble 0 → ∀ ⦃b : Fin 6⦄, b ∈ star remoteDouble 0 →
        BKWSevenState.opposite remoteDouble 0 a = BKWSevenState.opposite remoteDouble 0 b → a=b
    decide

end MathPapers.Combinatorics.BKWEdgePaletteExamples
