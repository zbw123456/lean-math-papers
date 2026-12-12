import MathPapers.Combinatorics.BKWElevenHighDifference
import MathPapers.Combinatorics.BKWElevenHighProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the residual board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenHighGrid12
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep12

def rank : Fin 26 → ℕ := ![0,1,2,3,3,4,4,3,3,3,3,4,3,3,3,3,3,4,5,4,5,3,4,5,5,3]

def pairs : List (Fin 26 × Fin 26) := [(1,0),(2,0),(2,1),(3,2),(3,0),(4,3),(4,0),(5,3),(5,0),(5,4),(6,3),(6,5),(6,0),(6,4),(7,3),(7,4),(8,7),(8,4),(9,7),(9,4),(9,8),(10,7),(10,8),(11,10),(11,5),(11,8),(12,10),(12,11),(12,8),(13,10),(13,11),(13,8),(13,12),(14,10),(14,12),(15,14),(15,1),(15,12),(16,14),(16,15),(16,12),(16,9),(17,5),(17,1),(17,15),(17,11),(18,2),(18,14),(18,17),(18,1),(18,15),(19,18),(19,6),(19,17),(19,1),(19,15),(20,3),(20,18),(20,10),(20,5),(20,17),(20,11),(21,13),(21,9),(21,16),(22,6),(22,19),(22,21),(22,9),(22,16),(23,7),(23,14),(23,22),(23,21),(23,9),(23,16),(24,3),(24,18),(24,23),(24,6),(24,19),(24,22),(25,10),(25,23),(25,13),(25,21)]

def rows : List Row := BKWElevenHighGrid12Blocks.schedule

def slot : Fin 26 → Item 11 20 := ![.inr 2,.inr 6,.inl 7,.inl 0,.inr 3,.inr 0,.inr 1,.inl 9,.inr 10,.inr 14,.inl 2,.inr 8,.inr 11,.inr 9,.inl 10,.inr 7,.inr 15,.inr 4,.inl 1,.inr 5,.inl 5,.inr 13,.inr 12,.inl 3,.inl 6,.inl 8]

def position : Item 11 20 → Fin 26 := Sum.elim ![3,18,10,23,0,20,24,2,25,7,14] ![5,6,0,4,17,19,1,15,11,13,8,12,22,21,9,16,0,0,0,0]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 26 => i)).Perm (expected rank pairs) := by decide

open BKWElevenHighGrid12Blocks

theorem exact_end (p : List Int) : BKWHostSixLight.scan finalRows p = terminal p := by
  unfold finalRows terminal
  apply BKWElevenHighDifference.step
  intro j
  apply BKWElevenHighDifference.step3
  intro k
  rfl

theorem scan_value : scan rows [] = -1035115197960818282987520000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans
    ((BKWElevenHighEnd.agree finalRows terminal exact_end prefixRows []).trans BKWElevenHighGrid12Blocks.numerical)

theorem coefficient_value : (poly pairs).coeff (target rank) = -1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 1035115197960818282987520000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 26, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenHighProof.solve graph rank pairs slot position {.inl 4,.inr 16,.inr 17,.inr 18,.inr 19} inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenHighGrid12
