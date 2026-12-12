import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase0Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase0
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 0

def rank : Fin 17 → ℕ := ![0,0,1,2,3,4,2,2,3,3,3,3,3,4,4,4,4]

def pairs : List (Fin 17 × Fin 17) := [(3,2),(4,2),(4,3),(5,2),(5,4),(5,3),(6,4),(7,6),(7,3),(8,2),(8,6),(8,7),(9,5),(9,2),(9,8),(10,9),(10,2),(10,8),(11,10),(11,4),(11,6),(12,10),(12,11),(12,3),(12,7),(13,5),(13,3),(13,12),(13,7),(14,9),(14,13),(14,10),(14,11),(14,12),(15,5),(15,14),(15,4),(15,11),(15,6),(16,9),(16,15),(16,13),(16,8),(16,6),(16,7)]

def rows : List Row := BKWElevenCubicCase0Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![9,15,13,1,0,5,14,16] ![2,10,8,4,11,6,3,12,7]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -2972033482752 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase0Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -1 := by
  have v := signed_sum rows rank pairs (by decide) (by decide) trace_agrees
  have scale : (∏ i, ((rank i).factorial : ℤ)) = 2972033482752 := by decide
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

end MathPapers.Combinatorics.BKWElevenCubicCase0
