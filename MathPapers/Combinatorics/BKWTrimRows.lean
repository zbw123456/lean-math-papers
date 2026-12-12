import MathPapers.Combinatorics.BKWVariableLists
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Scan finite input rows, retaining at most the prescribed number of
distinct colours. Each retained-tail lookup costs at most its length. -/
namespace MathPapers.Combinatorics.BKWTrimRows
open Finset BKWVariableLists
variable {n : ℕ} {C : Type*} [DecidableEq C]

structure Row (C : Type*) where
  colors : List C
  count : ℕ
  cost : ℕ
  deriving Repr

def trim (k : ℕ) : List C → Row C
  | [] => ⟨[],0,1⟩
  | x::xs =>
    let r := trim k xs
    if r.count=k then ⟨r.colors,r.count,r.cost+2⟩
    else if x ∈ r.colors then ⟨r.colors,r.count,r.cost+r.count+3⟩
    else ⟨x::r.colors,r.count+1,r.cost+r.count+3⟩

theorem invariant (k : ℕ) (xs : List C) :
    (trim k xs).colors.Nodup ∧ (trim k xs).count=(trim k xs).colors.length ∧ (trim k xs).count≤k ∧
    (trim k xs).colors.toFinset ⊆ xs.toFinset ∧
    ((trim k xs).count=k ∨ (trim k xs).colors.toFinset=xs.toFinset) ∧
    (trim k xs).cost ≤ 1+xs.length*(k+3) := by
  induction xs with
  | nil => simp [trim]
  | cons x xs ih =>
    obtain ⟨clean,ct,le,sub,full,time⟩ := ih
    have bound : 1+(x::xs).length*(k+3)=1+xs.length*(k+3)+(k+3) := by simp [Nat.succ_mul,Nat.add_assoc]
    have skipped : (trim k xs).cost+2 ≤ 1+(x::xs).length*(k+3) := by rw [bound]; omega
    have checked : (trim k xs).cost+(trim k xs).count+3 ≤ 1+(x::xs).length*(k+3) := by rw [bound]; omega
    simp only [trim]
    split
    · rename_i cap
      exact ⟨clean,ct,le,sub.trans (by simp),Or.inl cap,skipped⟩
    · rename_i short
      have all := full.resolve_left short
      split
      · rename_i mem
        have hx := sub (List.mem_toFinset.mpr mem)
        exact ⟨clean,ct,le,sub.trans (by simp),Or.inr (by simpa [hx] using all),checked⟩
      · rename_i fresh
        refine ⟨List.nodup_cons.mpr ⟨fresh,clean⟩,by simp [ct],Nat.succ_le_of_lt (lt_of_le_of_ne le short),?_,Or.inr ?_,checked⟩
        · simp only [List.toFinset_cons]; exact insert_subset_insert _ sub
        · simp [all]

theorem kept (k : ℕ) (xs : List C) : (trim k xs).colors.toFinset.card=min k xs.toFinset.card := by
  obtain ⟨clean,ct,le,sub,full,_⟩ := invariant k xs
  have num := List.toFinset_card_of_nodup clean
  rcases full with cap|same
  · have := card_le_card sub
    omega
  · rw [←same]
    omega

def table (k : ℕ) (V : Input n C) := Vector.ofFn (fun x => (trim k (V.get x)).colors)

theorem read (k : ℕ) (V : Input n C) (x) : (table k V).get x=(trim k (V.get x)).colors := by
  simp [table,Vector.get]

theorem room {u k : ℕ} (V : Input n C) (x) (small : u≤k) (enough : u≤(V.get x).toFinset.card) :
    u≤((table k V).get x).toFinset.card := by rw [read,kept]; exact le_min small enough

theorem originally (k : ℕ) (V : Input n C) (x) {c : C} (h : c ∈ (table k V).get x) : c ∈ V.get x := by
  rw [read] at h
  exact List.mem_toFinset.mp ((invariant k _).2.2.2.1 (List.mem_toFinset.mpr h))

theorem width (k : ℕ) (V : Input n C) (x) : ((table k V).get x).length ≤ k := by
  rw [read,←(invariant k _).2.1]; exact (invariant k _).2.2.1

def charge (k : ℕ) (V : Input n C) := ∑ x, (trim k (V.get x)).cost

def entries (V : Input n C) := ∑ x, (V.get x).length

theorem linear (k : ℕ) (V : Input n C) : charge k V ≤ n+entries V*(k+3) := by
  unfold charge entries
  calc _ ≤ ∑ x : Fin n,(1+(V.get x).length*(k+3)) := sum_le_sum (fun x _ => (invariant k _).2.2.2.2.2)
       _ = _ := by simp [sum_add_distrib,sum_mul]

example : (trim 2 [9,9,4,4,9]).colors.toFinset={4,9} := by decide
example : (trim 0 [8,8,2]).count=0 := by decide

end MathPapers.Combinatorics.BKWTrimRows
