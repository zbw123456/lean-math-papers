import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the cube host on eight vertices. -/
namespace MathPapers.Combinatorics.BKWCubicCube
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWGridDifference BKWCubicGrid

def graph : Multi 8 12 := ⟨#v[0,0,0,1,1,1,2,2,2,3,3,3],#v[5,6,7,4,6,7,4,5,7,4,5,6],by decide⟩

def rank : Fin 20 → ℕ := ![3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

def pairs : List (Fin 20 × Fin 20) := [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1),(5,4),(5,1),(6,4),(6,1),(6,5),(7,3),(7,5),(8,4),(8,5),(8,7),(9,0),(9,8),(9,3),(9,7),(10,9),(10,3),(10,7),(11,8),(11,5),(11,7),(12,9),(12,10),(13,12),(13,10),(13,11),(14,12),(14,8),(14,13),(14,11),(15,12),(15,2),(15,13),(15,10),(16,0),(16,12),(16,2),(16,15),(17,14),(17,4),(17,16),(17,6),(18,17),(18,14),(18,13),(18,11),(18,6),(19,17),(19,16),(19,2),(19,15),(19,18),(19,6)]

def rows : List Row := [(3,[]),(3,[0]),(3,[1,0]),(3,[2,1,0]),(3,[3,2]),(3,[0,3]),(3,[1,4,0]),(3,[3,1]),(3,[3,2,0]),(3,[8,0,5,1]),(3,[0,6,2]),(3,[2,5,3]),(3,[2,1]),(3,[0,2,1]),(3,[1,5,0,2]),(3,[2,12,1,4]),(3,[15,3,13,0]),(3,[2,12,0,10]),(3,[0,3,4,6,11]),(3,[1,2,16,3,0,12])]

def position : Item 8 12 → Fin 20 := Sum.elim ![0,12,8,17,14,4,16,9] ![1,2,3,13,15,10,11,5,7,18,6,19]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 20 => i)).Perm (expected rank pairs) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem scan_value : scan rows [] = -175495605123022848 := by decide

theorem coefficient_value : (poly pairs).coeff (target rank) = -48 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 3656158440062976 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 20, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 4 4 := by
  intro V E hv he
  apply BKWCubicPullback.table graph V E ⟨position,distinct⟩ rank pairs (by decide)
    (by rw [coefficient_value]; decide) conflicts
  intro o
  rcases o with v|e
  · exact (by decide : ∀ x, rank (position (.inl x))+1≤4) v |>.trans (hv v)
  · exact (by decide : ∀ x, rank (position (.inr x))+1≤4) e |>.trans (he e)

end MathPapers.Combinatorics.BKWCubicCube
