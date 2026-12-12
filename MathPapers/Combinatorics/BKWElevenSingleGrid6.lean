import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid6Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid6
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep6

def rank : Fin 24 → ℕ := ![0,1,2,3,2,3,4,4,3,3,4,4,3,5,4,4,3,5,4,4,5,5,5,3]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,0),(2,1),(3,2),(3,0),(3,1),(4,2),(4,0),(5,4),(5,0),(6,4),(6,5),(6,0),(7,4),(7,5),(7,0),(7,6),(8,4),(8,5),(9,8),(9,5),(10,7),(10,1),(11,6),(11,1),(11,10),(12,1),(12,11),(12,10),(13,2),(13,12),(13,1),(13,11),(13,10),(14,9),(14,6),(14,11),(15,9),(15,14),(15,7),(15,10),(16,9),(16,14),(16,15),(16,12),(17,4),(17,13),(17,14),(17,6),(17,11),(18,17),(18,3),(18,14),(18,6),(18,11),(19,3),(19,18),(19,15),(19,7),(19,10),(20,4),(20,13),(20,19),(20,15),(20,7),(20,10),(21,8),(21,17),(21,20),(21,9),(21,16),(21,14),(21,15),(22,2),(22,17),(22,20),(22,3),(22,18),(22,19),(23,21),(23,13),(23,16),(23,12)]

def rows : List Row := BKWElevenSingleGrid6Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inr 13,.inr 17,.inl 8,.inr 5,.inl 3,.inr 12,.inr 14,.inr 15,.inl 6,.inr 8,.inr 19,.inr 18,.inr 16,.inl 4,.inr 10,.inr 11,.inr 9,.inl 9,.inr 6,.inr 7,.inl 10,.inl 2,.inl 1,.inl 7]

def position : Item 11 20 → Fin 24 := Sum.elim ![0,22,21,4,13,0,8,23,2,17,20] ![0,0,0,0,0,3,18,19,9,16,14,15,5,0,6,7,12,1,11,10]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 6134015987915960195481600000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid6Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 3067007993957980097740800000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 0 0 1 2 3 4 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid6
