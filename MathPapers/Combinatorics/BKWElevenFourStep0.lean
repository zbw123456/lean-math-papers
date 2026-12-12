import MathPapers.Combinatorics.BKWElevenFourData

/-! Relabel the first 1 rows by checked permutations. -/
namespace MathPapers.Combinatorics.BKWElevenFourStep0
open BKWElevenFourData
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def move (a : Fin 1) (n : Fin 15) : Move 1 :=
  match a.val,n.val with
  | 0,0 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,3,4,5] j⟩
  | 0,1 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,2,1,3,4,5] j⟩
  | 0,2 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,3,1,2,4,5] j⟩
  | 0,3 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,4,1,2,3,5] j⟩
  | 0,4 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,5,1,2,3,4] j⟩
  | 0,5 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![1,2,0,3,4,5] j⟩
  | 0,6 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![1,3,0,2,4,5] j⟩
  | 0,7 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![1,4,0,2,3,5] j⟩
  | 0,8 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![1,5,0,2,3,4] j⟩
  | 0,9 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![2,3,0,1,4,5] j⟩
  | 0,10 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![2,4,0,1,3,5] j⟩
  | 0,11 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![2,5,0,1,3,4] j⟩
  | 0,12 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![3,4,0,1,2,5] j⟩
  | 0,13 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![3,5,0,1,2,4] j⟩
  | 0,14 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![4,5,0,1,2,3] j⟩
  | _,_ => ⟨0,id,id⟩

theorem checked : ∀ a n, works 0 (add (stage0 a) 0 (pair n)) stage1 (move a n) := by
  decide

end MathPapers.Combinatorics.BKWElevenFourStep0
