import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid3Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid3
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep3

def rank : Fin 24 → ℕ := ![0,1,2,3,3,3,4,2,3,3,3,3,3,4,4,4,5,5,5,4,4,4,5,5]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,1),(2,0),(3,1),(3,0),(4,3),(4,0),(5,3),(5,0),(5,4),(6,3),(6,0),(6,5),(6,4),(7,4),(8,3),(8,4),(8,7),(9,8),(9,4),(9,7),(10,5),(10,9),(11,3),(11,5),(11,10),(12,11),(12,5),(12,7),(12,10),(13,6),(13,12),(13,7),(14,6),(14,13),(14,10),(14,9),(15,2),(15,6),(15,13),(15,14),(16,3),(16,15),(16,6),(16,13),(16,14),(17,16),(17,11),(17,8),(17,14),(17,10),(17,9),(18,16),(18,11),(18,8),(18,13),(18,12),(18,7),(19,17),(19,14),(19,10),(19,9),(20,18),(20,13),(20,12),(20,7),(20,19),(21,2),(21,15),(21,20),(21,19),(22,1),(22,16),(22,2),(22,21),(22,15),(23,22),(23,18),(23,17),(23,21),(23,20),(23,19)]

def rows : List Row := BKWElevenSingleGrid3Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inr 8,.inl 6,.inr 1,.inl 2,.inr 11,.inr 10,.inr 9,.inr 15,.inl 10,.inr 19,.inr 18,.inl 9,.inr 14,.inr 13,.inr 17,.inr 3,.inl 8,.inl 4,.inl 3,.inr 16,.inr 12,.inr 2,.inl 0,.inl 7]

def position : Item 11 20 → Fin 24 := Sum.elim ![22,0,3,18,17,0,1,23,16,11,8] ![0,2,21,15,0,0,0,0,0,6,5,4,20,13,12,7,19,14,10,9]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -1533503996978990048870400000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid3Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 766751998489495024435200000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 1 4 5 6 7 0 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid3
