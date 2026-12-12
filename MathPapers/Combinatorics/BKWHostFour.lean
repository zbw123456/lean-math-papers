import MathPapers.Combinatorics.BKWTenFiveHosts
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWHostFourBlocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the nineteen-edge board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWHostFour
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWTenFiveHosts.host4

def rank : Fin 29 → ℕ := ![0,1,2,3,4,3,4,4,4,4,4,4,5,4,4,4,5,5,4,4,4,4,5,4,4,4,4,5,5]

def pairs : List (Fin 29 × Fin 29) := [(1,0),(2,1),(2,0),(3,1),(3,2),(3,0),(4,1),(4,2),(4,3),(4,0),(5,1),(5,2),(6,5),(6,2),(7,5),(7,2),(7,6),(8,5),(8,7),(8,2),(8,6),(9,7),(9,3),(10,6),(10,9),(10,3),(11,8),(11,9),(11,3),(11,10),(12,1),(12,11),(12,9),(12,3),(12,10),(13,5),(13,12),(13,8),(13,11),(14,13),(14,8),(14,11),(14,0),(15,7),(15,9),(15,14),(15,0),(16,13),(16,1),(16,14),(16,15),(16,0),(17,5),(17,12),(17,16),(17,7),(17,9),(17,15),(18,13),(18,8),(18,11),(18,14),(19,17),(19,7),(19,9),(19,18),(19,15),(20,6),(20,10),(20,18),(20,19),(21,13),(21,17),(21,18),(21,19),(21,20),(22,5),(22,12),(22,21),(22,6),(22,10),(22,20),(23,22),(23,4),(23,6),(23,10),(23,20),(24,16),(24,14),(24,15),(24,0),(25,21),(25,18),(25,19),(25,20),(25,24),(26,4),(26,23),(26,25),(26,24),(27,21),(27,16),(27,26),(27,25),(27,24),(28,27),(28,1),(28,22),(28,26),(28,4),(28,23)]

def rows : List Row := BKWHostFourBlocks.schedule

def position : Item 10 19 → Fin 29 := Sum.elim ![28,5,12,21,16,27,13,17,1,22] ![26,4,23,8,7,2,6,11,9,3,10,25,18,19,20,24,14,15,0]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 29 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 15004527489565696400052166569492480000000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWHostFourBlocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 10 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 1500452748956569640005216656949248000000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 29, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists4 : mixedChoosable graph 6 5 := by
  intro V E hv he
  apply BKWCubicPullback.table graph V E ⟨position,distinct⟩ rank pairs (by decide)
    (by rw [coefficient_value]; decide) conflicts
  intro o
  rcases o with v|e
  · exact (by decide : ∀ x, rank (position (.inl x))+1≤6) v |>.trans (hv v)
  · exact (by decide : ∀ x, rank (position (.inr x))+1≤5) e |>.trans (he e)

end MathPapers.Combinatorics.BKWHostFour
