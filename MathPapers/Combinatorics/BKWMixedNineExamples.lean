import MathPapers.Combinatorics.BKWMixedNineAlgorithm

/-! A five-list input for the nine-vertex coefficient host, three parallel
edges under the high-shore criterion, and a disconnected graph with
more than nine vertices. -/
namespace MathPapers.Combinatorics.BKWMixedNineExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm

def colors : Vector ℕ 9 × Vector ℕ 16 := (#v[4,4,3,0,4,3,0,2,1],#v[0,3,1,2,2,1,3,0,1,2,0,4,2,1,4,3])

def ordered {k : ℕ} (v : Vector ℕ k) : Input k ℕ := Vector.ofFn fun i => v.get i :: (List.range 5).erase (v.get i)

theorem legal : totalLegal BKWFourFiveCollision.graph (ordered colors.1) (ordered colors.2) colors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

#guard solve BKWFourFiveCollision.graph (ordered colors.1) (ordered colors.2) == some colors

def parallelEdges : Multi 2 3 := ⟨#v[0,1,0],#v[1,0,1],by decide⟩

theorem parallel : mixedChoosable parallelEdges 5 3 := by
  apply BKWTwoHighShore.mixed parallelEdges (fun x => decide (x=1))
  · unfold twoColor
    decide
  · decide
  · decide

def twins : Multi 12 12 := ⟨#v[0,1,2,3,4,5,6,7,8,9,10,11],#v[1,2,3,4,5,0,7,8,9,10,11,6],by decide⟩

theorem order_card {n} (S : Finset (Fin n)) : BKWNineRestriction.size S=S.card := by
  simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card (BKWNineRestriction.map_all S)

theorem twin_components : mixedChoosable twins 4 3 := by
  have cap : maxDegree twins=2 := by decide
  rw [←show maxDegree twins+2=4 by rw [cap],←show maxDegree twins+1=3 by rw [cap]]
  apply BKWMixedNine.components twins (by unfold simple Function.Injective; decide) (fun x => decide (x.val%2=1))
  · unfold twoColor
    decide
  · intro x
    let B := univ.filter (fun y : Fin 12 => y.val/6=x.val/6)
    have self : x∈B := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have stays : ∀ i j, linked twins i j → i.val/6=j.val/6 := by decide
    have sub : component twins univ x ⊆ B := by
      apply connected_subset twins (component_connected twins univ x) (subset_univ _)
        ⟨x,(component_spec twins univ (mem_univ x)).1,self⟩
      intro i hi j _ edge
      exact mem_filter.mpr ⟨mem_univ _, (stays i j edge).symm.trans (mem_filter.mp hi).2⟩
    have bound : B.card≤9 := (by decide : ∀ x : Fin 12, (univ.filter (fun y : Fin 12 => y.val/6=x.val/6)).card≤9) x
    exact (order_card (component twins univ x)).le.trans ((card_le_card sub).trans bound)

end MathPapers.Combinatorics.BKWMixedNineExamples
