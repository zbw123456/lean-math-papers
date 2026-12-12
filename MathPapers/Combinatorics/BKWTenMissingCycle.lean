import MathPapers.Combinatorics.BKWCubicTenHosts
import MathPapers.Combinatorics.BKWLightGridBridge
import MathPapers.Combinatorics.BKWTenMissingCycleBlocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a cubic five-by-five board. -/
set_option Elab.async false

namespace MathPapers.Combinatorics.BKWTenMissingCycle
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWGridDifference BKWCubicGrid

abbrev graph := BKWCubicTenHosts.graph false

def rank : Fin 25 → ℕ := ![2,2,3,3,2,3,2,2,3,3,3,3,4,3,3,3,3,3,3,3,3,4,4,4,4]

def pairs : List (Fin 25 × Fin 25) := [(1,0),(2,1),(2,0),(3,0),(3,2),(4,0),(4,3),(5,0),(5,2),(5,3),(6,0),(6,5),(7,6),(7,5),(8,4),(8,3),(8,7),(9,4),(9,3),(9,8),(10,1),(10,2),(10,9),(11,1),(11,4),(11,10),(11,9),(12,4),(12,6),(12,8),(12,7),(13,11),(13,10),(13,9),(14,1),(14,2),(14,10),(15,12),(15,8),(15,7),(16,6),(16,5),(16,7),(17,14),(17,15),(18,13),(18,14),(18,17),(19,18),(19,13),(19,16),(20,19),(20,16),(20,15),(20,17),(21,6),(21,19),(21,16),(21,20),(22,12),(22,21),(22,15),(22,20),(22,17),(23,21),(23,11),(23,19),(23,18),(23,13),(24,23),(24,1),(24,22),(24,18),(24,14),(24,17)]

def rows : List Row := BKWTenMissingCycleBlocks.schedule

def position : Item 10 15 → Fin 25 := Sum.elim ![23,1,4,6,22,0,12,21,24,11] ![19,18,13,2,14,10,3,8,9,5,7,16,15,20,17]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 25 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 359414999291950792704 :=
  (BKWLightGridBridge.scan_eq rows []).trans BKWTenMissingCycleBlocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 3 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 119804999763983597568 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 25, ((rank i).factorial : ℤ)) at v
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

end MathPapers.Combinatorics.BKWTenMissingCycle
