import MathPapers.Combinatorics.BKWElevenSingleProof
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenSingleGrid9Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenSingleGrid9
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep9

def rank : Fin 24 → ℕ := ![0,1,2,3,3,3,3,3,3,3,3,3,3,3,5,4,4,4,4,4,5,5,5,5]

def pairs : List (Fin 24 × Fin 24) := [(1,0),(2,1),(2,0),(3,1),(3,0),(3,2),(4,1),(4,2),(5,4),(5,2),(6,4),(6,2),(6,5),(7,3),(7,5),(8,1),(8,3),(8,7),(9,8),(9,3),(9,7),(10,1),(10,0),(11,10),(11,0),(11,9),(12,10),(12,0),(12,11),(12,6),(13,12),(13,6),(14,10),(14,4),(14,12),(14,6),(14,13),(15,14),(15,12),(15,6),(15,13),(16,9),(16,11),(16,15),(17,16),(17,7),(17,5),(17,15),(18,9),(18,11),(18,16),(18,13),(19,18),(19,7),(19,5),(19,17),(19,13),(20,8),(20,4),(20,7),(20,5),(20,17),(20,19),(21,8),(21,10),(21,9),(21,11),(21,16),(21,18),(22,21),(22,20),(22,14),(22,18),(22,19),(22,13),(23,21),(23,20),(23,14),(23,16),(23,17),(23,15)]

def rows : List Row := BKWElevenSingleGrid9Blocks.schedule

def slot : Fin 24 → Item 11 20 := ![.inr 6,.inl 1,.inr 7,.inr 5,.inl 8,.inr 13,.inr 17,.inr 12,.inl 6,.inr 8,.inl 7,.inr 9,.inr 16,.inr 19,.inl 4,.inr 18,.inr 10,.inr 14,.inr 11,.inr 15,.inl 3,.inl 2,.inl 10,.inl 9]

def position : Item 11 20 → Fin 24 := Sum.elim ![0,1,21,20,14,0,8,10,4,23,22] ![0,0,0,0,0,3,0,2,9,11,16,18,7,5,17,19,12,6,15,13]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 24 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -287531999433560634163200000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenSingleGrid9Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 143765999716780317081600000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 24, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : mixedChoosable graph 6 5 := by
  apply BKWElevenSingleProof.solve graph rank pairs slot position 0 0 1 2 3 4 inverse conflicts (by decide) (by rw [coefficient_value]; decide) <;> decide

end MathPapers.Combinatorics.BKWElevenSingleGrid9
