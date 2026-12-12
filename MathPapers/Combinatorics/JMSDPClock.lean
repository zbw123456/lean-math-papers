import MathPapers.Combinatorics.JMSDPCycle

/-! A scan clock for the path recurrence. Lookup of the last cell and one
transition are charged as one predicate probe. -/
namespace MathPapers.Combinatorics.JMSDPClock
open JMSDPPath JMSDPCycle
variable {α β : Type*}

def findCost (p : α → Bool) : List α → ℕ
  | [] => 1
  | x::xs => 1 + if p x then 0 else findCost p xs

def mapCost (cost : α → ℕ) : List α → ℕ
  | [] => 1
  | x::xs => cost x + 1 + mapCost cost xs

def firstCost (cost : α → ℕ) (f : α → Option β) : List α → ℕ
  | [] => 1
  | x::xs => cost x + 1 + if (f x).isSome then 0 else firstCost cost f xs

theorem find_le (p : α → Bool) (xs : List α) : findCost p xs ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [findCost]
  | cons x xs ih => rw [findCost,List.length_cons]; split <;> omega

theorem map_le (cost : α → ℕ) (xs : List α) {c : ℕ} (le : ∀ a, cost a ≤ c) :
    mapCost cost xs ≤ xs.length*(c+1)+1 := by
  induction xs with
  | nil => simp [mapCost]
  | cons x xs ih =>
    rw [mapCost,List.length_cons,Nat.succ_mul]
    have := le x
    omega

theorem first_le (cost : α → ℕ) (f : α → Option β) (xs : List α) :
    firstCost cost f xs ≤ mapCost cost xs := by
  induction xs with
  | nil => simp [firstCost,mapCost]
  | cons x xs ih => rw [firstCost,mapCost]; split <;> omega

variable (L : ℕ → List α) (step : ℕ → α → α → Bool) (a : α)

def scanCost : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let prev := scan L step a t
    scanCost t + mapCost (fun x => findCost (fun p => step t (p t) x) prev) (L (t+1))

def attemptCost (t : ℕ) :=
  scanCost L step a t + findCost (fun p => step t (p t) a) (scan L step a t)

def solveCost (t : ℕ) :=
  firstCost (fun x => attemptCost L step x t) (attempt L step t) (L 0)

def bound (w t : ℕ) := w * ((1+t*(w*(w+2)+1))+(w+1)+1) + 1

variable {w : ℕ} (pos : 1 ≤ w) (width : ∀ i, (L i).length ≤ w)
include pos width

theorem frontier (t : ℕ) : (scan L step a t).length ≤ w := by
  cases t with
  | zero => exact pos
  | succ t => exact (List.length_filterMap_le ..).trans (width _)

theorem layer (t : ℕ) : scanCost L step a t ≤ 1 + t*(w*(w+2)+1) := by
  induction t with
  | zero => simp [scanCost]
  | succ t ih =>
    rw [scanCost,Nat.succ_mul,←add_assoc]
    apply Nat.add_le_add ih
    refine (map_le _ _ (c := w+1) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width _)) 1)
    intro x
    exact (find_le ..).trans (Nat.succ_le_succ (frontier L step a pos width t))

theorem time (t : ℕ) : solveCost L step t ≤ bound w t := by
  apply (first_le ..).trans
  refine (map_le _ _ (c := (1+t*(w*(w+2)+1))+(w+1)) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width 0)) 1)
  intro x
  exact Nat.add_le_add (layer L step x pos width t)
    ((find_le ..).trans (Nat.succ_le_succ (frontier L step x pos width t)))

end MathPapers.Combinatorics.JMSDPClock
