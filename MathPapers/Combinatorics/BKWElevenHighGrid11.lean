import MathPapers.Combinatorics.BKWElevenHighDifference
import MathPapers.Combinatorics.BKWElevenHighProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the residual board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenHighGrid11
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep11

def rank : Fin 26 → ℕ := ![0,1,2,3,4,1,3,3,3,3,3,3,3,3,4,5,4,5,4,3,3,3,3,5,5,5]

def pairs : List (Fin 26 × Fin 26) := [(1,0),(2,1),(2,0),(3,2),(3,1),(3,0),(4,2),(4,1),(4,3),(4,0),(5,1),(6,2),(6,5),(6,1),(7,6),(7,5),(7,1),(8,2),(8,3),(9,8),(9,3),(10,8),(10,9),(10,3),(11,2),(11,0),(12,11),(12,10),(12,0),(13,11),(13,9),(13,12),(13,0),(14,4),(14,9),(14,13),(15,8),(15,11),(15,14),(15,9),(15,13),(16,14),(16,4),(16,5),(17,15),(17,2),(17,16),(17,14),(17,4),(18,17),(18,16),(18,14),(18,4),(18,7),(19,18),(19,7),(20,19),(20,10),(20,12),(21,16),(21,19),(21,20),(21,5),(22,21),(22,19),(22,20),(23,22),(23,8),(23,11),(23,20),(23,10),(23,12),(24,17),(24,22),(24,6),(24,18),(24,19),(24,7),(25,17),(25,22),(25,6),(25,16),(25,21),(25,5)]

def rows : List Row := BKWElevenHighGrid11Blocks.schedule

def slot : Fin 26 → Item 11 20 := ![.inr 18,.inr 10,.inl 9,.inr 14,.inr 3,.inr 8,.inl 2,.inr 9,.inl 3,.inr 12,.inr 13,.inl 4,.inr 17,.inr 16,.inr 2,.inl 7,.inr 0,.inl 0,.inr 1,.inr 5,.inr 6,.inr 4,.inl 1,.inl 8,.inl 6,.inl 5]

def position : Item 11 20 → Fin 26 := Sum.elim ![17,22,6,8,11,25,24,15,23,2,0] ![16,18,14,4,21,19,20,0,5,7,1,0,9,10,3,0,13,12,0,0]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 26 => i)).Perm (expected rank pairs) := by decide

open BKWElevenHighGrid11Blocks

theorem exact_end (p : List Int) : BKWHostSixLight.scan finalRows p = terminal p := by
  unfold finalRows terminal
  apply BKWElevenHighDifference.step
  intro j
  apply BKWElevenHighDifference.step
  intro k
  apply BKWElevenHighDifference.step
  intro l
  rfl

theorem scan_value : scan rows [] = -1725191996601363804979200000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans
    ((BKWElevenHighEnd.agree finalRows terminal exact_end prefixRows []).trans BKWElevenHighGrid11Blocks.numerical)

theorem coefficient_value : (poly pairs).coeff (target rank) = -8 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 215648999575170475622400000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 26, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenHighProof.solve graph rank pairs slot position {.inl 10,.inr 7,.inr 11,.inr 15,.inr 19} inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenHighGrid11
