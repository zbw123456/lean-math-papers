import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWHostSixLightBridge
import MathPapers.Combinatorics.BKWElevenCubicCase3Blocks
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Exact mixed-list coefficient for a three-column board. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace MathPapers.Combinatorics.BKWElevenCubicCase3
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWHostSixGrid
open BKWCubicGrid (poly target clash)

abbrev graph := BKWElevenCubicTables.graph 3

def rank : Fin 17 → ℕ := ![0,1,2,2,2,3,2,2,3,4,4,3,2,2,3,4,3]

def pairs : List (Fin 17 × Fin 17) := [(2,1),(3,2),(3,1),(4,3),(4,2),(5,3),(5,2),(5,1),(6,4),(6,2),(7,6),(8,5),(8,6),(8,7),(9,4),(9,8),(9,6),(9,7),(10,3),(10,9),(10,5),(10,8),(11,10),(11,5),(11,8),(12,11),(12,7),(13,11),(13,1),(13,12),(14,3),(14,1),(14,13),(15,10),(15,14),(15,11),(15,13),(15,12),(16,9),(16,15),(16,7),(16,12)]

def rows : List Row := BKWElevenCubicCase3Blocks.schedule

def position : Item 8 9 → Fin 17 := Sum.elim ![10,4,14,16,0,3,9,15] ![5,8,11,2,6,1,13,7,12]

theorem distinct : Function.Injective position := by
  change ∀ x y, position x=position y → x=y
  decide

theorem conflicts : ∀ x y, conflict graph x y → clash pairs (position x) (position y) := by decide

theorem trace_agrees : (trace rows [] (fun i : Fin 17 => i)).Perm (expected rank pairs) := by decide

theorem scan_value : scan rows [] = -27518828544 :=
  (BKWHostSixLightBridge.scan_eq rows []).trans BKWElevenCubicCase3Blocks.numerical

theorem coefficient_value : (poly pairs).coeff (target rank) = -2 := by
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

end MathPapers.Combinatorics.BKWElevenCubicCase3
