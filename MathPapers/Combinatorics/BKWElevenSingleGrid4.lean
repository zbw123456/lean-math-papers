import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid4Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid4
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep4

def rank : Fin 24 → ℕ := ![0,1,2,3,2,3,3,3,3,4,4,4,4,5,4,5,4,4,5,5,3,3,3,5]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,1),(2,0),(3,1),(3,2),(3,0),(4,1),(4,2),(5,4),(5,2),(6,5),(6,0),(7,4),(7,5),(7,6),(8,7),(8,5),(8,6),(9,4),(9,2),(9,5),(10,4),(10,2),(10,9),(10,5),(11,10),(11,0),(11,6),(12,9),(12,0),(12,6),(12,11),(13,1),(13,7),(13,0),(13,12),(13,6),(13,11),(14,8),(14,10),(14,11),(15,4),(15,13),(15,14),(15,10),(15,11),(16,15),(16,3),(16,14),(16,10),(16,11),(17,8),(17,14),(17,9),(17,12),(18,4),(18,13),(18,17),(18,9),(18,12),(19,18),(19,7),(19,15),(19,17),(19,8),(19,14),(20,19),(20,17),(20,8),(20,14),(21,3),(21,16),(21,20),(22,19),(22,21),(22,20),(23,22),(23,1),(23,15),(23,21),(23,3),(23,16)]

def rows : List Row := BKWElevenSingleGrid4Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inr 16,.inl 7,.inr 12,.inr 6,.inl 3,.inr 14,.inr 18,.inl 9,.inr 10,.inr 13,.inr 15,.inr 19,.inr 17,.inl 4,.inr 11,.inl 10,.inr 7,.inr 9,.inl 8,.inl 2,.inr 8,.inr 5,.inl 6,.inl 1]

def position : Item 11 20 → Fin 24 := Sum.elim ![0,23,19,4,13,0,22,1,18,7,15] ![0,0,0,0,0,21,3,16,20,17,8,14,2,9,5,10,0,12,6,11]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 3067007993957980097740800000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid4Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 4 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 766751998489495024435200000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 0 0 1 2 3 4 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid4
