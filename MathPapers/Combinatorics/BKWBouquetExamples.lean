import MathPapers.Combinatorics.BKWBouquetCore

/-! Two four-cycles with a common vertex, and bundles of multiplicity
three. The centre has just one available colour. -/
namespace MathPapers.Combinatorics.BKWBouquetExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon

def flowers : Multi 7 12 := ⟨#v[0,1,2,1,2,3,0,4,5,4,5,6],
  #v[1,2,1,2,3,0,4,5,4,5,6,0],by decide⟩

def side : Fin 7 → Bool := ![false,true,false,true,true,false,true]

theorem bipartite : twoColor flowers univ side := by
  have h : ∀ i, side (flowers.first.get i)≠side (flowers.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h e
  · exact (h e).symm

theorem boundary : maxDegree flowers=4 ∧
    maxDegree flowers+2 < (star flowers 0).card+(nbr flowers univ 0).card ∧
    (∀ x : Fin 7, x≠0 → (nbr flowers univ x).card≤2) := by decide

def vertices : Input 7 ℕ := Vector.ofFn fun i => if i=0 then [0] else [0,1,2,3,4,5]

def edges : Input 12 ℕ := Vector.ofFn fun e =>
  if incident flowers 0 e then [0,1,2,3,4] else [0,1,2,3]

theorem singleton : ∃ t, BKWBouquet.solve flowers 0 0 vertices edges=some t ∧
    totalLegal flowers vertices edges t ∧ t.1.get 0=0 := by
  apply BKWBouquet.solve_correct flowers side bipartite 0
    (by unfold BKWBouquetVertices.exceptional; decide)
    (fun x h => Or.inl (boundary.2.2 x h)) 0 vertices edges <;> decide

end MathPapers.Combinatorics.BKWBouquetExamples
