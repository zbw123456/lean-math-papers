import MathPapers.Combinatorics.BKWElevenFourData

/-! Relabel the first 2 rows by checked permutations. -/
namespace MathPapers.Combinatorics.BKWElevenFourStep1
open BKWElevenFourData
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def move (a : Fin 1) (n : Fin 15) : Move 3 :=
  match a.val,n.val with
  | 0,0 => ⟨0,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,3,4,5] j⟩
  | 0,1 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,3,4,5] j⟩
  | 0,2 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![0,1,3,2,4,5] j⟩
  | 0,3 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![0,1,4,2,3,5] j⟩
  | 0,4 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![0,1,5,2,3,4] j⟩
  | 0,5 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![1,0,2,3,4,5] j⟩
  | 0,6 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![1,0,3,2,4,5] j⟩
  | 0,7 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![1,0,4,2,3,5] j⟩
  | 0,8 => ⟨1,fun i => ![0,1,2,3,4] i,fun j => ![1,0,5,2,3,4] j⟩
  | 0,9 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,3,4,5] j⟩
  | 0,10 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,4,3,5] j⟩
  | 0,11 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,2,5,3,4] j⟩
  | 0,12 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,3,4,2,5] j⟩
  | 0,13 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,3,5,2,4] j⟩
  | 0,14 => ⟨2,fun i => ![0,1,2,3,4] i,fun j => ![0,1,4,5,2,3] j⟩
  | _,_ => ⟨0,id,id⟩

theorem checked : ∀ a n, works 1 (add (stage1 a) 1 (pair n)) stage2 (move a n) := by
  decide

end MathPapers.Combinatorics.BKWElevenFourStep1
