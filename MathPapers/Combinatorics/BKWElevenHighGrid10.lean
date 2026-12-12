import MathPapers.Combinatorics.BKWElevenHighDifference
import MathPapers.Combinatorics.BKWElevenHighProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the residual board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenHighGrid10
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep10

def rank : Fin 27 → ℕ := ![0,1,2,3,4,3,3,3,3,3,3,4,4,5,3,5,4,4,5,4,3,3,3,3,5,5,5]

def pairs : List (Fin 27 × Fin 27) := [(1,0),(2,0),(2,1),(3,0),(3,2),(3,1),(4,0),(4,3),(4,2),(4,1),(5,0),(5,2),(6,5),(6,2),(7,5),(7,6),(7,2),(8,3),(8,6),(9,0),(9,8),(9,3),(10,9),(10,8),(10,3),(10,7),(11,8),(11,6),(11,4),(12,8),(12,6),(12,11),(12,1),(13,9),(13,5),(13,8),(13,6),(13,11),(13,12),(14,12),(14,1),(15,13),(15,0),(15,14),(15,12),(15,1),(16,15),(16,14),(16,12),(16,1),(17,11),(17,4),(17,16),(18,13),(18,0),(18,17),(18,11),(18,4),(19,18),(19,17),(19,11),(19,4),(19,14),(20,17),(20,16),(21,20),(21,19),(21,14),(22,20),(22,21),(22,10),(22,7),(23,22),(23,20),(23,21),(24,23),(24,18),(24,15),(24,20),(24,17),(24,16),(25,23),(25,9),(25,5),(25,22),(25,10),(25,7),(26,23),(26,18),(26,15),(26,21),(26,19),(26,14)]

def rows : List Row := BKWElevenHighGrid10Blocks.schedule

def slot : Fin 27 → Item 11 20 := ![.inl 10,.inr 19,.inr 11,.inr 7,.inr 15,.inl 2,.inr 10,.inr 8,.inr 6,.inl 1,.inr 4,.inr 14,.inr 18,.inl 9,.inr 17,.inl 4,.inr 16,.inr 12,.inl 3,.inr 13,.inr 2,.inr 3,.inr 0,.inl 0,.inl 7,.inl 5,.inl 8]

def position : Item 11 20 → Fin 27 := Sum.elim ![23,9,5,18,15,25,0,24,26,13,0] ![22,0,20,21,10,0,8,3,7,0,6,2,17,19,11,4,16,14,12,1]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 27 => i)).Perm (expected rank pairs) := by decide

open BKWElevenHighGrid10Blocks

theorem exact_end (p : List Int) : BKWHostSixLight.scan finalRows p = terminal p := by
  unfold finalRows terminal
  apply BKWElevenHighDifference.step
  intro j
  apply BKWElevenHighDifference.step
  intro k
  apply BKWElevenHighDifference.step
  intro l
  rfl

theorem scan_value : scan rows [] = -4968552950211927758340096000000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans
    ((BKWElevenHighEnd.agree finalRows terminal exact_end prefixRows []).trans BKWElevenHighGrid10Blocks.numerical)

theorem coefficient_value : (poly pairs).coeff (target rank) = -2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 2484276475105963879170048000000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 27, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenHighProof.solve graph rank pairs slot position {.inl 6,.inr 1,.inr 5,.inr 9} inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenHighGrid10
