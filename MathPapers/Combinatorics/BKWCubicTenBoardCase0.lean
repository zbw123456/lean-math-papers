import MathPapers.Combinatorics.BKWCubicTenBoardData

/-! Checked slices of one sorted five-row degree pattern. -/
namespace MathPapers.Combinatorics.BKWCubicTenBoardCase0
open BKWCubicTenBoardData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem trial0 : slice 0 0 = true := by decide

private theorem trial1 : slice 0 1 = true := by decide

private theorem trial2 : slice 0 2 = true := by decide

private theorem trial3 : slice 0 3 = true := by decide

private theorem trial4 : slice 0 4 = true := by decide

private theorem trial5 : slice 0 5 = true := by decide

private theorem trial6 : slice 0 6 = true := by decide

private theorem trial7 : slice 0 7 = true := by decide

private theorem trial8 : slice 0 8 = true := by decide

private theorem trial9 : slice 0 9 = true := by decide

theorem verified : (b : Fin 10) → slice 0 b.val=true
  | ⟨0,_⟩ => trial0
  | ⟨1,_⟩ => trial1
  | ⟨2,_⟩ => trial2
  | ⟨3,_⟩ => trial3
  | ⟨4,_⟩ => trial4
  | ⟨5,_⟩ => trial5
  | ⟨6,_⟩ => trial6
  | ⟨7,_⟩ => trial7
  | ⟨8,_⟩ => trial8
  | ⟨9,_⟩ => trial9

end MathPapers.Combinatorics.BKWCubicTenBoardCase0
