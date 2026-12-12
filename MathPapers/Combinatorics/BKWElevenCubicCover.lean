import MathPapers.Combinatorics.BKWElevenCubicTables
import MathPapers.Combinatorics.BKWCubicTenBoardProof

/-! Relabel the first column by its support. The remaining two
three-element supports give one hundred ordered cases. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCover
open Finset BKWElevenCubicTables BKWCubicTenBoardData BKWCubicTenBoardProof
set_option Elab.async false
set_option maxHeartbeats 3200000

structure Witness where
  host : Fin 7
  row : Fin 5 → Fin 5
  col : Fin 3 → Fin 3

def witness (a b : Fin 10) : Witness :=
  match a.val,b.val with
  | 0,0 => ⟨0,![0,1,2,3,4],![0,1,2]⟩
  | 0,1 => ⟨1,![0,1,2,3,4],![0,1,2]⟩
  | 0,2 => ⟨1,![0,1,2,4,3],![0,1,2]⟩
  | 0,3 => ⟨1,![0,2,1,3,4],![0,1,2]⟩
  | 0,4 => ⟨1,![0,2,1,4,3],![0,1,2]⟩
  | 0,5 => ⟨2,![0,1,2,3,4],![0,1,2]⟩
  | 0,6 => ⟨1,![2,0,1,3,4],![0,1,2]⟩
  | 0,7 => ⟨1,![2,0,1,4,3],![0,1,2]⟩
  | 0,8 => ⟨2,![1,0,2,3,4],![0,1,2]⟩
  | 0,9 => ⟨2,![1,2,0,3,4],![0,1,2]⟩
  | 1,0 => ⟨1,![0,1,2,3,4],![0,2,1]⟩
  | 1,1 => ⟨1,![0,1,3,2,4],![2,0,1]⟩
  | 1,2 => ⟨4,![0,1,2,3,4],![0,1,2]⟩
  | 1,3 => ⟨3,![0,1,2,3,4],![0,1,2]⟩
  | 1,4 => ⟨5,![0,1,2,3,4],![0,1,2]⟩
  | 1,5 => ⟨5,![0,1,3,2,4],![1,0,2]⟩
  | 1,6 => ⟨3,![1,0,2,3,4],![0,1,2]⟩
  | 1,7 => ⟨5,![1,0,2,3,4],![0,1,2]⟩
  | 1,8 => ⟨5,![1,0,3,2,4],![1,0,2]⟩
  | 1,9 => ⟨6,![0,1,2,3,4],![0,1,2]⟩
  | 2,0 => ⟨1,![0,1,2,4,3],![0,2,1]⟩
  | 2,1 => ⟨4,![0,1,2,3,4],![0,2,1]⟩
  | 2,2 => ⟨1,![0,1,3,4,2],![2,0,1]⟩
  | 2,3 => ⟨5,![0,1,2,4,3],![0,1,2]⟩
  | 2,4 => ⟨3,![0,1,2,4,3],![0,1,2]⟩
  | 2,5 => ⟨5,![0,1,3,4,2],![1,0,2]⟩
  | 2,6 => ⟨5,![1,0,2,4,3],![0,1,2]⟩
  | 2,7 => ⟨3,![1,0,2,4,3],![0,1,2]⟩
  | 2,8 => ⟨5,![1,0,3,4,2],![1,0,2]⟩
  | 2,9 => ⟨6,![0,1,2,4,3],![0,1,2]⟩
  | 3,0 => ⟨1,![0,2,1,3,4],![0,2,1]⟩
  | 3,1 => ⟨3,![0,1,2,3,4],![0,2,1]⟩
  | 3,2 => ⟨5,![0,1,2,4,3],![0,2,1]⟩
  | 3,3 => ⟨1,![0,3,1,2,4],![2,0,1]⟩
  | 3,4 => ⟨4,![0,2,1,3,4],![0,1,2]⟩
  | 3,5 => ⟨5,![0,3,1,2,4],![1,0,2]⟩
  | 3,6 => ⟨3,![1,2,0,3,4],![0,1,2]⟩
  | 3,7 => ⟨5,![1,2,0,3,4],![0,1,2]⟩
  | 3,8 => ⟨6,![0,2,1,3,4],![0,1,2]⟩
  | 3,9 => ⟨5,![1,3,0,2,4],![1,0,2]⟩
  | 4,0 => ⟨1,![0,2,1,4,3],![0,2,1]⟩
  | 4,1 => ⟨5,![0,1,2,3,4],![0,2,1]⟩
  | 4,2 => ⟨3,![0,1,2,4,3],![0,2,1]⟩
  | 4,3 => ⟨4,![0,2,1,3,4],![0,2,1]⟩
  | 4,4 => ⟨1,![0,3,1,4,2],![2,0,1]⟩
  | 4,5 => ⟨5,![0,3,1,4,2],![1,0,2]⟩
  | 4,6 => ⟨5,![1,2,0,4,3],![0,1,2]⟩
  | 4,7 => ⟨3,![1,2,0,4,3],![0,1,2]⟩
  | 4,8 => ⟨6,![0,2,1,4,3],![0,1,2]⟩
  | 4,9 => ⟨5,![1,3,0,4,2],![1,0,2]⟩
  | 5,0 => ⟨2,![0,1,2,3,4],![0,2,1]⟩
  | 5,1 => ⟨5,![0,1,3,2,4],![1,2,0]⟩
  | 5,2 => ⟨5,![0,1,3,4,2],![1,2,0]⟩
  | 5,3 => ⟨5,![0,3,1,2,4],![1,2,0]⟩
  | 5,4 => ⟨5,![0,3,1,4,2],![1,2,0]⟩
  | 5,5 => ⟨2,![0,3,4,1,2],![2,0,1]⟩
  | 5,6 => ⟨6,![2,0,1,3,4],![0,2,1]⟩
  | 5,7 => ⟨6,![2,0,1,4,3],![0,2,1]⟩
  | 5,8 => ⟨6,![2,3,4,0,1],![2,0,1]⟩
  | 5,9 => ⟨6,![2,4,3,0,1],![2,0,1]⟩
  | 6,0 => ⟨1,![2,0,1,3,4],![0,2,1]⟩
  | 6,1 => ⟨3,![1,0,2,3,4],![0,2,1]⟩
  | 6,2 => ⟨5,![1,0,2,4,3],![0,2,1]⟩
  | 6,3 => ⟨3,![1,2,0,3,4],![0,2,1]⟩
  | 6,4 => ⟨5,![1,2,0,4,3],![0,2,1]⟩
  | 6,5 => ⟨6,![2,0,1,3,4],![0,1,2]⟩
  | 6,6 => ⟨1,![3,0,1,2,4],![2,0,1]⟩
  | 6,7 => ⟨4,![2,0,1,3,4],![0,1,2]⟩
  | 6,8 => ⟨5,![3,0,1,2,4],![1,0,2]⟩
  | 6,9 => ⟨5,![3,1,0,2,4],![1,0,2]⟩
  | 7,0 => ⟨1,![2,0,1,4,3],![0,2,1]⟩
  | 7,1 => ⟨5,![1,0,2,3,4],![0,2,1]⟩
  | 7,2 => ⟨3,![1,0,2,4,3],![0,2,1]⟩
  | 7,3 => ⟨5,![1,2,0,3,4],![0,2,1]⟩
  | 7,4 => ⟨3,![1,2,0,4,3],![0,2,1]⟩
  | 7,5 => ⟨6,![2,0,1,4,3],![0,1,2]⟩
  | 7,6 => ⟨4,![2,0,1,3,4],![0,2,1]⟩
  | 7,7 => ⟨1,![3,0,1,4,2],![2,0,1]⟩
  | 7,8 => ⟨5,![3,0,1,4,2],![1,0,2]⟩
  | 7,9 => ⟨5,![3,1,0,4,2],![1,0,2]⟩
  | 8,0 => ⟨2,![1,0,2,3,4],![0,2,1]⟩
  | 8,1 => ⟨5,![1,0,3,2,4],![1,2,0]⟩
  | 8,2 => ⟨5,![1,0,3,4,2],![1,2,0]⟩
  | 8,3 => ⟨6,![0,2,1,3,4],![0,2,1]⟩
  | 8,4 => ⟨6,![0,2,1,4,3],![0,2,1]⟩
  | 8,5 => ⟨6,![2,3,4,0,1],![2,1,0]⟩
  | 8,6 => ⟨5,![3,0,1,2,4],![1,2,0]⟩
  | 8,7 => ⟨5,![3,0,1,4,2],![1,2,0]⟩
  | 8,8 => ⟨2,![3,0,4,1,2],![2,0,1]⟩
  | 8,9 => ⟨6,![4,2,3,0,1],![2,0,1]⟩
  | 9,0 => ⟨2,![1,2,0,3,4],![0,2,1]⟩
  | 9,1 => ⟨6,![0,1,2,3,4],![0,2,1]⟩
  | 9,2 => ⟨6,![0,1,2,4,3],![0,2,1]⟩
  | 9,3 => ⟨5,![1,3,0,2,4],![1,2,0]⟩
  | 9,4 => ⟨5,![1,3,0,4,2],![1,2,0]⟩
  | 9,5 => ⟨6,![2,4,3,0,1],![2,1,0]⟩
  | 9,6 => ⟨5,![3,1,0,2,4],![1,2,0]⟩
  | 9,7 => ⟨5,![3,1,0,4,2],![1,2,0]⟩
  | 9,8 => ⟨6,![4,2,3,0,1],![2,1,0]⟩
  | 9,9 => ⟨2,![3,4,0,1,2],![2,0,1]⟩
  | _,_ => ⟨0,id,id⟩

def board (a b : Fin 10) (j : Fin 3) (i : Fin 5) : Bool :=
  bit (if j=0 then 10 else if j=1 then 10+a.val else 10+b.val) i

def cell (h : Fin 7) (j : Fin 3) (i : Fin 5) : Prop :=
  ∃ e : Fin 9, ((graph h).first.get e).val = i.val ∧ ((graph h).second.get e).val = j.val + 5

instance (h : Fin 7) (j : Fin 3) (i : Fin 5) : Decidable (cell h j i) := by
  unfold cell
  infer_instance

theorem checked : ∀ a b : Fin 10, let w := witness a b
    (∀ i k, w.row i=w.row k → i=k) ∧ (∀ j k, w.col j=w.col k → j=k) ∧
    ∀ j i, board a b j i = true ↔ cell w.host (w.col j) (w.row i) := by decide

theorem label (f : Fin 5 → Bool) (deg : count f=3) : ∃ t : Fin 10, ∀ i, bit (10+t.val) i = f i :=
  (by decide : ∀ f : Fin 5 → Bool, count f=3 → ∃ t : Fin 10, ∀ i, bit (10+t.val) i = f i) f deg

theorem cover (A : Fin 3 → Fin 5 → Bool) (deg : ∀ j, (univ.filter (fun i => A j i = true)).card = 3) :
    ∃ (h : Fin 7) (r : Fin 5 ≃ Fin 5) (c : Fin 3 ≃ Fin 3), ∀ j i, A j i = true ↔
      ∃ e : Fin 9, ((graph h).first.get e).val = (r i).val ∧ ((graph h).second.get e).val = (c j).val + 5 := by
  have d (j) : count (A j)=3 := (count_eq _).trans (deg j)
  let p := Equiv.ofBijective (columnRank (A 0)) ⟨column_injective _,Finite.surjective_of_injective (column_injective _)⟩
  obtain ⟨a,ha⟩ := label (A 1 ∘ p.symm) (by rw [count_comp,d])
  obtain ⟨b,hb⟩ := label (A 2 ∘ p.symm) (by rw [count_comp,d])
  have eq (j : Fin 3) (i : Fin 5) : board a b j (p i)=A j i := by
    fin_cases j
    · change bit 10 (columnRank (A 0) i)=A 0 i
      simpa [d] using first_row (A 0) (Or.inr (d 0)) i
    · change bit (10+a.val) (p i)=A 1 i
      simpa using ha (p i)
    · change bit (10+b.val) (p i)=A 2 i
      simpa using hb (p i)
  obtain ⟨hr,hc,ok⟩ := checked a b
  let w := witness a b
  have ri : Function.Injective w.row := fun _ _ h => hr _ _ h
  have ci : Function.Injective w.col := fun _ _ h => hc _ _ h
  refine ⟨w.host,p.trans (Equiv.ofBijective w.row ⟨ri,Finite.surjective_of_injective ri⟩),
    Equiv.ofBijective w.col ⟨ci,Finite.surjective_of_injective ci⟩,fun j i => ?_⟩
  rw [←eq j i]
  exact ok j (p i)

end MathPapers.Combinatorics.BKWElevenCubicCover
