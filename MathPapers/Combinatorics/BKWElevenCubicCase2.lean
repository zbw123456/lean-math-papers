import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase2Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase2
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 2

def rank : Fin 17 → ℕ := ![0,1,2,3,2,2,1,2,2,3,2,3,4,4,4,3,3]

def pairs : List (Fin 17 × Fin 17) := [(1,0),(2,1),(2,0),(3,2),(3,1),(3,0),(4,2),(4,1),(5,2),(5,0),(7,6),(8,7),(9,3),(9,8),(9,7),(10,8),(10,6),(11,9),(11,3),(11,10),(11,6),(12,2),(12,9),(12,11),(12,3),(13,12),(13,9),(13,8),(13,7),(14,12),(14,11),(14,10),(14,6),(15,13),(15,14),(15,8),(15,10),(16,13),(16,14),(16,7),(16,6)]

def rows : List Row := BKWElevenCubicCase2Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![12,15,16,4,5,13,14,2] ![9,11,3,8,10,7,6,1,0]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -6879707136 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase2Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 6879707136 := by decide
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

end MathPapers.Combinatorics.BKWElevenCubicCase2
