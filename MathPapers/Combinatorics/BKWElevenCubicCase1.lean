import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase1Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase1
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 1

def rank : Fin 17 → ℕ := ![0,1,1,2,2,2,2,3,3,3,3,3,4,3,3,4,4]

def pairs : List (Fin 17 × Fin 17) := [(2,1),(4,3),(5,4),(5,3),(6,4),(6,5),(7,3),(7,5),(8,3),(8,7),(8,5),(9,3),(9,8),(10,9),(10,8),(10,1),(11,9),(11,8),(11,10),(11,6),(12,9),(12,4),(12,11),(12,6),(13,12),(13,11),(13,7),(13,6),(14,10),(14,13),(14,7),(14,1),(15,9),(15,2),(15,10),(15,14),(15,1),(16,12),(16,3),(16,15),(16,13),(16,7),(16,14)]

def rows : List Row := BKWElevenCubicCase1Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![9,16,4,2,0,12,3,15] ![11,8,10,13,7,14,6,5,1]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 61917364224 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase1Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 61917364224 := by decide
  change scan rows [] = (poly pairs).coeff (target rank) * (∏ i : Fin 17, ((rank i).factorial : ℤ)) at v
  rw [scan_value,scale] at v
  omega

theorem lists : BKWElevenCubicTables.admits graph := by
  intro V E hv he
  apply BKWCubicPullback.table graph V E ⟨position,distinct⟩ rank pairs (by decide)
    (by rw [coefficient_value]; decide) conflicts
  intro o
  rcases o with v|e
  · exact (by decide : ∀ x, rank (position (.inl x))+1≤BKWElevenCubicTables.vNeed graph x) v |>.trans (hv v)
  · exact (by decide : ∀ x, rank (position (.inr x))+1≤BKWElevenCubicTables.eNeed graph x) e |>.trans (he e)

end MathPapers.Combinatorics.BKWElevenCubicCase1
