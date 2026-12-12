import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase4Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase4
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 4

def rank : Fin 17 → ℕ := ![1,1,1,2,2,3,3,2,1,3,3,4,4,4,4,2,2]

def pairs : List (Fin 17 × Fin 17) := [(2,1),(3,2),(3,1),(4,2),(4,1),(5,2),(5,4),(5,1),(6,4),(6,0),(7,4),(7,6),(8,7),(9,5),(9,6),(9,0),(10,5),(10,9),(10,7),(10,8),(11,2),(11,5),(11,10),(11,9),(12,11),(12,10),(12,7),(12,8),(13,2),(13,12),(13,4),(13,7),(13,6),(14,11),(14,13),(14,9),(14,6),(14,0),(15,14),(15,0),(16,12),(16,8)]

def rows : List Row := BKWElevenCubicCase4Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![11,13,3,16,15,2,12,14] ![5,10,9,4,7,6,1,8,0]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -41278242816 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase4Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -3 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 13759414272 := by decide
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

end MathPapers.Combinatorics.BKWElevenCubicCase4
