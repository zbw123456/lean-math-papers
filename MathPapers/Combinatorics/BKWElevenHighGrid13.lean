import MathPapers.Combinatorics.BKWElevenHighProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenHighGrid13Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the residual board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenHighGrid13
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep13

def rank : Fin 27 → ℕ := ![0,1,2,3,2,3,3,3,3,4,4,5,4,4,5,4,4,4,5,4,4,3,3,3,3,5,5]

def pairs : List (Fin 27 × Fin 27) := [(1,0),(2,1),(2,0),(3,1),(3,2),(3,0),(4,1),(4,0),(5,4),(5,0),(6,2),(6,5),(7,4),(7,6),(7,5),(8,7),(8,6),(8,5),(9,4),(9,0),(9,5),(10,4),(10,0),(10,5),(10,9),(11,1),(11,7),(11,2),(11,6),(12,11),(12,2),(12,6),(12,10),(13,11),(13,2),(13,6),(13,12),(13,9),(14,11),(14,4),(14,13),(14,9),(15,14),(15,8),(15,13),(15,9),(16,14),(16,15),(16,13),(16,9),(17,12),(17,10),(17,16),(18,11),(18,4),(18,17),(18,12),(18,10),(19,18),(19,3),(19,17),(19,12),(19,10),(20,18),(20,14),(20,17),(20,16),(21,20),(21,17),(21,16),(22,21),(22,3),(22,19),(23,22),(23,21),(23,8),(23,15),(24,20),(24,22),(24,23),(24,21),(25,24),(25,1),(25,18),(25,22),(25,3),(25,19),(26,24),(26,7),(26,14),(26,23),(26,8),(26,15)]

def rows : List Row := BKWElevenHighGrid13Blocks.schedule

def slot : Fin 27 → Item 11 20 := ![.inr 7,.inl 1,.inr 6,.inr 5,.inl 10,.inr 11,.inr 10,.inl 2,.inr 9,.inr 19,.inr 15,.inl 9,.inr 14,.inr 18,.inl 4,.inr 16,.inr 17,.inr 13,.inl 3,.inr 12,.inl 8,.inr 3,.inr 1,.inr 2,.inl 0,.inl 6,.inl 7]

def position : Item 11 20 → Fin 27 := Sum.elim ![24,1,7,18,14,0,25,26,20,11,4] ![0,22,23,21,0,3,2,0,0,8,6,5,19,17,12,10,15,16,13,9]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 27 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 10599579627118779217792204800000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenHighGrid13Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 4 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 2649894906779694804448051200000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 27, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenHighProof.solve graph rank pairs slot position {.inl 5,.inr 0,.inr 4,.inr 8} inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenHighGrid13
