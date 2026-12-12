import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the split host on eight vertices. -/
namespace MathPapers.Combinatorics.BKWCubicSplit
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWGridDifference BKWCubicGrid

def graph : Multi 8 11 := ⟨#v[0,0,0,1,1,1,2,2,2,3,3],#v[4,5,6,4,5,6,4,5,7,7,6],by decide⟩

def rank : Fin 19 → ℕ := ![2,2,2,3,2,3,3,3,3,3,3,2,3,4,4,3,2,3,3]

def pairs : List (Fin 19 × Fin 19) := [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,1),(5,3),(5,4),(5,1),(6,5),(6,4),(6,1),(7,3),(7,0),(8,7),(8,0),(8,6),(9,7),(9,8),(9,0),(9,4),(10,7),(10,5),(10,9),(10,4),(11,8),(11,6),(12,10),(12,9),(12,4),(12,11),(13,7),(13,5),(13,8),(13,6),(13,11),(14,10),(14,13),(14,12),(14,11),(15,14),(15,12),(15,11),(16,15),(16,2),(17,3),(17,16),(17,2),(18,14),(18,17),(18,15),(18,16)]

def rows : List Row := [(2,[]),(2,[0]),(2,[1,0]),(3,[2,1,0]),(2,[2]),(3,[1,0,3]),(3,[0,1,4]),(3,[3,6]),(3,[0,7,1]),(3,[1,0,8,4]),(3,[2,4,0,5]),(2,[2,4]),(3,[1,2,7,0]),(4,[5,7,4,6,1]),(4,[3,0,1,2]),(3,[0,2,3]),(2,[0,13]),(3,[13,0,14]),(3,[3,0,2,1])]

def position : Item 8 11 → Fin 19 := Sum.elim ![7,5,14,17,10,13,3,18] ![9,8,0,4,6,1,12,11,15,16,2]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 19 => i)).Perm (expected rank pairs) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem scan_value : scan rows [] = 26748301344768 := by decide

theorem coefficient_value : (poly pairs).coeff (target rank) = 2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 13374150672384 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 19, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 5 4 := by
  intro V E hv he
  apply BKWCubicPullback.table graph V E ⟨position,distinct⟩ rank pairs (by decide)
    (by rw [coefficient_value]; decide) conflicts
  intro o
  rcases o with v|e
  · exact (by decide : ∀ x, rank (position (.inl x))+1≤5) v |>.trans (hv v)
  · exact (by decide : ∀ x, rank (position (.inr x))+1≤4) e |>.trans (he e)

end MathPapers.Combinatorics.BKWCubicSplit
