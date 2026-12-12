import MathPapers.Combinatorics.BKWLightGridBridge
import MathPapers.Combinatorics.BKWFourFiveBlocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the 4 by 5 host with missing-column multiplicities 2,1,1. -/
set_option Elab.async false

namespace MathPapers.Combinatorics.BKWFourFiveCollision
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWGridDifference BKWCubicGrid

def graph : Multi 9 16 := ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],#v[5,6,7,8,5,6,7,8,4,6,7,8,4,5,7,8],by decide⟩

def rank : Fin 25 → ℕ := ![3,3,3,3,4,3,3,3,4,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]

def pairs : List (Fin 25 × Fin 25) := [(1,0),(2,1),(2,0),(3,2),(3,1),(3,0),(4,2),(4,1),(4,3),(4,0),(5,3),(6,5),(6,3),(7,5),(7,3),(7,6),(8,2),(8,7),(8,5),(8,3),(8,6),(9,1),(9,6),(10,1),(10,9),(10,7),(11,2),(11,10),(11,1),(11,9),(12,11),(12,10),(12,1),(12,9),(12,5),(13,11),(13,8),(13,9),(13,6),(14,13),(14,9),(14,6),(14,0),(15,13),(15,9),(15,6),(15,14),(15,4),(16,2),(16,13),(16,4),(16,15),(17,16),(17,10),(17,7),(17,4),(17,15),(18,11),(18,8),(18,16),(18,10),(18,7),(18,17),(19,2),(19,13),(19,0),(19,14),(20,19),(20,12),(20,5),(20,0),(20,14),(21,11),(21,8),(21,19),(21,12),(21,5),(21,20),(22,19),(22,20),(22,0),(22,14),(23,16),(23,22),(23,17),(23,4),(23,15),(24,19),(24,16),(24,22),(24,23)]

def rows : List Row := BKWFourFiveBlocks.schedule

def position : Item 9 16 → Fin 25 := Sum.elim ![11,8,19,16,24,18,21,2,13] ![10,12,1,9,7,5,3,6,22,20,0,14,23,17,4,15]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 25 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -122107157304408336588966199296 :=
  (BKWLightGridBridge.scan_eq rows []).trans BKWFourFiveBlocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 122107157304408336588966199296 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 25, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 5 5 := by
  intro V E hv he
  apply BKWCubicPullback.table graph V E ⟨position,distinct⟩ rank pairs (by decide)
    (by rw [coefficient_value]; decide) conflicts
  intro o
  rcases o with v|e
  · exact (by decide : ∀ x, rank (position (.inl x))+1≤5) v |>.trans (hv v)
  · exact (by decide : ∀ x, rank (position (.inr x))+1≤5) e |>.trans (he e)

end MathPapers.Combinatorics.BKWFourFiveCollision
