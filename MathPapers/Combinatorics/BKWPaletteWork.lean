import MathPapers.Combinatorics.BKWColorLabels
import MathPapers.Combinatorics.BKWTrimRows
import Mathlib.Algebra.BigOperators.Fin

/-! Charge the first-occurrence search while encoding each retained colour.
All rows share one finite label table. -/
namespace MathPapers.Combinatorics.BKWPaletteWork
open Finset BKWVariableLists BKWColorLabels BKWTrimRows
variable {n : ℕ} {C : Type*}

theorem support_length (V : Input n C) : (support V).length=entries V := by
  have eq : List.ofFn (fun i : Fin n => V.get i) = V.toList := by
    apply List.ext_getElem <;> simp [Vector.get]
  rw [support,List.length_flatten,←eq,List.map_ofFn,List.sum_ofFn]
  rfl

variable [DecidableEq C]

def row (S : List C) : List C → List ℕ × ℕ
  | [] => ([],1)
  | c::cs =>
    let tail := row S cs
    let k := code S c
    (k::tail.1,tail.2+k+3)

theorem row_spec (S xs : List C) : (row S xs).1=xs.map (code S) ∧ (row S xs).2 ≤ 1+xs.length*(S.length+3) := by
  induction xs with
  | nil => simp [row]
  | cons c cs ih =>
    have le : code S c ≤ S.length := List.idxOf_le_length
    simp only [row,List.map_cons,List.length_cons,Nat.succ_mul,ih.1,true_and]
    omega

def labeled (S : List C) (V : Input n C) := Vector.ofFn (fun i => row S (V.get i))

theorem colors (S : List C) (V : Input n C) : (labeled S V).map Prod.fst=encode S V := by
  apply Vector.ext
  intro i hi
  simpa only [labeled,encode,Vector.getElem_map,Vector.getElem_ofFn] using (row_spec S (V.get ⟨i,hi⟩)).1

theorem cost (S : List C) (V : Input n C) : ∑ i,((labeled S V).get i).2 ≤ n+entries V*(S.length+3) := by
  calc _ ≤ ∑ i : Fin n,(1+(V.get i).length*(S.length+3)) :=
         sum_le_sum (fun i _ => by simpa only [labeled,BKWRegularize.row_get] using (row_spec S (V.get i)).2)
       _ = _ := by simp [entries,sum_add_distrib,sum_mul]

theorem trimmed_entries (k : ℕ) (V : Input n C) : entries (table k V) ≤ n*k := by
  calc _ ≤ ∑ _ : Fin n,k := sum_le_sum (fun i _ => width k V i)
       _ = _ := by simp

theorem encoded_entries (S : List C) (V : Input n C) : entries (encode S V)=entries V := by
  simp [entries,encoded_row]

end MathPapers.Combinatorics.BKWPaletteWork
