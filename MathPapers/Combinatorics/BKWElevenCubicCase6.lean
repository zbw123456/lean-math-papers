import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase6Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase6
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 6

def rank : Fin 17 → ℕ := ![1,1,2,1,2,2,2,2,2,3,3,3,3,4,4,3,2]

def pairs : List (Fin 17 × Fin 17) := [(1,0),(2,0),(2,1),(4,2),(4,3),(5,4),(5,3),(6,1),(7,0),(7,6),(8,7),(8,6),(8,5),(9,7),(9,6),(9,8),(10,9),(10,8),(10,5),(11,9),(11,7),(11,0),(12,9),(12,6),(12,1),(13,11),(13,12),(13,0),(13,1),(13,2),(14,10),(14,5),(14,4),(14,3),(15,13),(15,14),(15,2),(15,4),(16,14),(16,3)]

def rows : List Row := BKWElevenCubicCase6Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![11,12,10,15,16,9,13,14] ![7,0,6,1,8,5,2,4,3]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = 1146617856 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase6Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = 2 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 573308928 := by decide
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

end MathPapers.Combinatorics.BKWElevenCubicCase6
