import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid8Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid8
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep8

def rank : Fin 24 → ℕ := ![0,1,2,3,2,3,3,3,3,4,3,3,3,3,4,4,5,5,5,4,4,4,5,5]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,0),(2,1),(3,2),(3,0),(3,1),(4,0),(5,4),(5,1),(6,2),(6,5),(6,1),(7,6),(7,4),(7,5),(8,6),(8,5),(8,1),(9,6),(9,5),(9,8),(9,1),(10,7),(10,4),(10,5),(11,6),(11,8),(12,11),(12,3),(12,8),(13,11),(13,10),(13,12),(13,8),(14,4),(14,0),(14,9),(15,14),(15,12),(15,3),(15,9),(16,11),(16,2),(16,12),(16,15),(16,3),(17,7),(17,2),(17,4),(17,14),(17,0),(18,17),(18,16),(18,6),(18,14),(18,15),(18,9),(19,16),(19,12),(19,15),(19,3),(20,17),(20,4),(20,14),(20,0),(20,19),(21,10),(21,13),(21,20),(21,19),(22,7),(22,11),(22,21),(22,10),(22,13),(23,22),(23,17),(23,16),(23,21),(23,20),(23,19)]

def rows : List Row := BKWElevenSingleGrid8Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inr 11,.inr 19,.inl 10,.inr 15,.inr 9,.inr 16,.inl 4,.inl 7,.inr 17,.inr 18,.inr 2,.inl 8,.inr 13,.inr 3,.inr 10,.inr 14,.inl 3,.inl 2,.inl 9,.inr 12,.inr 8,.inr 1,.inl 0,.inl 6]

def position : Item 11 20 → Fin 24 := Sum.elim ![22,0,17,16,6,0,23,7,11,18,2] ![0,21,10,13,0,0,0,0,20,4,14,0,19,12,15,3,5,8,9,1]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 191687999622373756108800000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid8Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 191687999622373756108800000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 1 4 5 6 7 0 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid8
