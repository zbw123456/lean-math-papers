import MathPapers.Combinatorics.HMTNineSixSeven

/-! A linear assignment attaining 81, and the opposite extreme of six identical lists. -/
namespace MathPapers.Combinatorics.HMTNineExamples
open Finset HMTNineOverlap HMTNineLinear HMTPartitionLayers

def grid (i : Fin 6) : Finset ℕ := if i.val<3 then {3*i.val,3*i.val+1,3*i.val+2}
  else {i.val-3,i.val,i.val+3}

theorem grid_linear : linear grid := by unfold linear; decide

set_option maxRecDepth 8192 in
theorem grid_count : (badFour (range 9) grid univ).card=81 := by decide

theorem grid_triples : triple (range 9) grid := by unfold triple; decide

def same (_ : Fin 6) : Finset ℕ := {0,1,2}

set_option maxRecDepth 8192 in
theorem repeated_count : (badFour (range 9) same univ).card=15 := by decide

example (R : Fin 7 → Finset ℕ) (hr : ∀ j, R j ⊆ range 9 ∧ (R j).card=3) : hits same R :=
  HMTNineSixSeven.nine_six_seven (range 9) same R (by decide) (by decide) hr

end MathPapers.Combinatorics.HMTNineExamples
