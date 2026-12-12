import MathPapers.Combinatorics.BKWCubicTenHosts
import MathPapers.Combinatorics.BKWLightGridBridge
import MathPapers.Combinatorics.BKWTenMissingSplitBlocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a cubic five-by-five board. -/
set_option Elab.async false

namespace MathPapers.Combinatorics.BKWTenMissingSplit
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWGridDifference BKWCubicGrid

abbrev graph := BKWCubicTenHosts.graph true

def rank : Fin 25 → ℕ := ![2,2,2,3,3,3,2,3,3,3,3,3,3,3,2,3,3,4,4,3,3,3,4,4,4]

def pairs : List (Fin 25 × Fin 25) := [(1,0),(2,1),(2,0),(3,2),(3,0),(4,2),(4,3),(4,0),(5,2),(5,3),(6,5),(6,1),(7,6),(7,5),(7,3),(8,6),(8,1),(8,7),(8,0),(9,5),(9,7),(9,3),(10,1),(10,8),(10,9),(10,0),(11,5),(11,1),(11,9),(11,10),(12,6),(12,7),(12,8),(13,11),(13,9),(13,10),(14,13),(15,14),(15,12),(16,14),(16,15),(16,4),(17,14),(17,16),(17,15),(18,17),(18,11),(18,14),(18,13),(19,18),(19,14),(19,13),(20,15),(20,19),(20,12),(21,16),(21,19),(21,20),(21,4),(22,17),(22,6),(22,15),(22,20),(22,12),(23,17),(23,2),(23,16),(23,21),(23,4),(24,18),(24,23),(24,22),(24,19),(24,21),(24,20)]

def rows : List Row := BKWTenMissingSplitBlocks.schedule

def position : Item 10 15 → Fin 25 := Sum.elim ![17,24,6,11,2,5,1,18,23,22] ![14,16,15,19,21,20,7,8,12,9,10,13,3,0,4]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 25 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 599024998819917987840 :=
  (BKWLightGridBridge.scan_eq rows []).trans BKWTenMissingSplitBlocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 5 := by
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

end MathPapers.Combinatorics.BKWTenMissingSplit
