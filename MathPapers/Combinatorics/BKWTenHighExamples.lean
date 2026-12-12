import MathPapers.Combinatorics.BKWTenHighAlgorithm

/-! Four universal columns, two further columns of degree two, and
five available edge colours. Some edge rows have reversed endpoints. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWTenHighExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm

def graph : Multi 10 20 := ⟨#v[4,0,0,0,0,1,5,1,1,1,2,2,6,2,2,3,3,3,7,3],#v[0,5,6,7,8,4,1,6,7,8,4,5,2,7,9,4,5,6,3,9],by decide⟩

def side (x : Fin 10) := decide (4≤x.val)

theorem five_edges : mixedChoosable graph 7 5 :=
  BKWFourShoreFive.mixed graph (by unfold simple Function.Injective; decide) side
    (by
      have ends : ∀ e, side (graph.first.get e)≠side (graph.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm) (by decide) (by decide)

theorem full_columns : (BKWFourShoreFive.fullColumns graph side).card=4 := by decide

def colors : Vector ℕ 10 × Vector ℕ 20 := (#v[0,0,0,0,6,6,6,6,6,6],#v[1,2,3,4,5,2,3,4,5,1,3,4,5,1,2,4,5,1,2,3])

def preferred {n} (k : ℕ) (v : Vector ℕ n) : Input n ℕ := Vector.ofFn fun i =>
  v.get i :: (((List.range k).erase (v.get i)).take (k-1))

def inputs := (preferred 7 colors.1,preferred 5 colors.2)

theorem sizes : (∀ x, (inputs.1.get x).toFinset.card=7) ∧ (∀ e, (inputs.2.get e).toFinset.card=5) := by decide

theorem valid : totalLegal graph inputs.1 inputs.2 colors := by
  constructor
  · constructor
    · decide
    · have ends : ∀ e, colors.1.get (graph.first.get e)≠colors.1.get (graph.second.get e) := by decide
      rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm
  · constructor
    · constructor <;> decide
    · decide

#guard solve graph inputs.1 inputs.2 == some colors

end MathPapers.Combinatorics.BKWTenHighExamples
