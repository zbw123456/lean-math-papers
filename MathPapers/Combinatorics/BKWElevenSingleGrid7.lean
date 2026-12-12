import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid7Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid7
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep7

def rank : Fin 24 → ℕ := ![0,1,2,2,3,3,4,3,3,3,3,3,3,4,4,4,5,5,5,4,4,4,5,5]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,0),(2,1),(3,0),(3,1),(4,3),(4,1),(5,3),(5,1),(5,4),(6,3),(6,1),(6,4),(6,5),(7,2),(7,5),(8,3),(8,7),(8,5),(9,8),(9,7),(9,5),(10,4),(10,9),(11,3),(11,4),(11,10),(12,11),(12,4),(12,10),(13,6),(13,10),(13,9),(14,2),(14,7),(14,6),(14,13),(15,12),(15,14),(15,6),(15,13),(16,3),(16,15),(16,14),(16,6),(16,13),(17,0),(17,8),(17,16),(17,2),(17,7),(17,14),(18,11),(18,8),(18,16),(18,10),(18,9),(18,13),(19,17),(19,2),(19,7),(19,14),(20,18),(20,19),(20,10),(20,9),(20,13),(21,12),(21,15),(21,19),(21,20),(22,17),(22,18),(22,21),(22,19),(22,20),(23,22),(23,11),(23,16),(23,21),(23,12),(23,15)]

def rows : List Row := BKWElevenSingleGrid7Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inl 6,.inr 12,.inr 8,.inl 3,.inr 13,.inr 14,.inr 15,.inr 10,.inl 9,.inr 18,.inr 17,.inl 8,.inr 6,.inr 19,.inr 11,.inr 7,.inl 10,.inl 2,.inl 4,.inr 9,.inr 16,.inr 5,.inl 7,.inl 1]

def position : Item 11 20 → Fin 24 := Sum.elim ![0,23,17,3,18,0,0,22,11,8,16] ![0,0,0,0,0,21,12,15,2,19,7,14,1,4,5,6,20,10,9,13]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -766751998489495024435200000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid7Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 766751998489495024435200000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 0 0 1 2 3 4 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid7
