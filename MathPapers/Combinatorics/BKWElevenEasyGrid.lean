import MathPapers.Combinatorics.BKWElevenEasyFold
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenEasyGridBlocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for the four-row remainder. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenEasyGrid
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenFourTables.rep2

def rank : Fin 22 → ℕ := ![0,1,2,3,3,3,3,3,4,4,4,4,4,5,4,4,4,4,4,5,5,5]

def pairs : List (Fin 22 × Fin 22) := [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,1),(5,4),(5,2),(6,4),(6,5),(7,6),(7,4),(7,5),(8,6),(8,0),(8,4),(8,1),(9,8),(9,4),(9,1),(10,8),(10,4),(10,1),(10,9),(11,9),(11,5),(11,2),(12,10),(12,5),(12,2),(12,11),(13,6),(13,0),(13,5),(13,2),(13,11),(13,12),(14,8),(14,13),(14,10),(14,12),(15,14),(15,3),(15,10),(15,12),(16,14),(16,7),(16,15),(16,10),(16,12),(17,7),(17,16),(17,9),(17,11),(18,17),(18,3),(18,15),(18,9),(18,11),(19,8),(19,13),(19,17),(19,18),(19,9),(19,11),(20,6),(20,19),(20,14),(20,7),(20,17),(20,16),(21,0),(21,19),(21,14),(21,3),(21,18),(21,15)]

def rows : List Row := BKWElevenEasyGridBlocks.schedule

def slot : Fin 22 → Item 11 20 := ![.inl 8,.inr 13,.inr 17,.inr 9,.inr 12,.inr 16,.inl 7,.inr 5,.inl 3,.inr 14,.inr 15,.inr 18,.inr 19,.inl 4,.inl 10,.inr 11,.inr 7,.inr 6,.inr 10,.inl 9,.inl 1,.inl 2]

def position : Item 11 20 → Fin 22 := Sum.elim ![0,20,21,8,13,0,0,6,0,19,14] ![0,0,0,0,0,7,17,16,0,3,18,15,4,1,9,10,5,2,11,12]

theorem inverse : ∀ i, position (slot i)=i := by decide

theorem conflicts : ∀ i j, conflict graph (slot i) (slot j) → clash pairs i j := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 22 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 408934399194397346365440000 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenEasyGridBlocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 204467199597198673182720000 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 22, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

end MathPapers.Combinatorics.BKWElevenEasyGrid
