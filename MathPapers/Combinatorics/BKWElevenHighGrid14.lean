import MathPapers.Combinatorics.BKWElevenHighProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenHighGrid14Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the residual board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenHighGrid14
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep14

def rank : Fin 26 → ℕ := ![0,1,2,3,4,3,3,3,3,3,3,4,3,4,5,4,3,3,3,3,3,3,3,5,5,5]

def pairs : List (Fin 26 × Fin 26) := [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,3),(4,1),(4,2),(5,0),(5,2),(6,5),(6,2),(7,5),(7,6),(7,2),(8,5),(8,7),(9,8),(9,3),(9,7),(10,8),(10,0),(10,9),(10,3),(11,8),(11,4),(11,9),(11,7),(12,10),(12,9),(12,3),(13,11),(13,4),(13,12),(14,8),(14,0),(14,13),(14,11),(14,4),(15,14),(15,13),(15,11),(15,4),(16,1),(16,6),(17,0),(17,16),(17,1),(18,17),(18,15),(18,16),(18,1),(19,15),(19,18),(20,13),(20,19),(20,12),(21,20),(21,19),(21,16),(21,6),(22,20),(22,19),(22,21),(23,14),(23,22),(23,10),(23,13),(23,20),(23,12),(24,14),(24,22),(24,17),(24,15),(24,19),(24,18),(25,22),(25,17),(25,5),(25,21),(25,16),(25,6)]

def rows : List Row := BKWElevenHighGrid14Blocks.schedule

def slot : Fin 26 → Item 11 20 := ![.inl 9,.inr 14,.inr 18,.inr 10,.inr 3,.inl 4,.inr 17,.inr 16,.inl 7,.inr 9,.inl 2,.inr 2,.inr 8,.inr 0,.inl 0,.inr 1,.inr 13,.inl 3,.inr 12,.inr 5,.inr 4,.inr 6,.inl 1,.inl 5,.inl 6,.inl 8]

def position : Item 11 20 → Fin 26 := Sum.elim ![14,22,10,17,5,23,24,8,25,0,0] ![13,15,11,4,20,19,21,0,12,9,3,0,18,16,1,0,7,6,2,0]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 26 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 129389399745102285373440000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenHighGrid14Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 64694699872551142686720000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 26, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenHighProof.solve graph rank pairs slot position {.inl 10,.inr 7,.inr 11,.inr 15,.inr 19} inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenHighGrid14
