import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A sequential list/vector cost semantics. The index is an upper bound; the clock counts
charges on the evaluated branch. The separate clock thunk lets clients execute a result
without traversing the inputs again to collect profiling data. -/
namespace MathPapers.Combinatorics.BKWMachine

structure Rows (α : Type*) (n : ℕ) where
  items : List α
  size_le : items.length ≤ n

structure Work (cap : ℕ) (α : Type*) where
  value : α
  clock : Unit → ℕ
  bounded : clock () ≤ cap

def pay (k : ℕ) (a : α) : Work k α := ⟨a, fun _ => k, Nat.le_refl _⟩

def widen (x : Work k α) (h : k ≤ b) : Work b α := ⟨x.value,x.clock,x.bounded.trans h⟩

def seq (x : Work k α) (f : α → Work j β) : Work (k+j+1) β :=
  let y := f x.value
  ⟨y.value, fun _ => x.clock () + y.clock () + 1, Nat.add_le_add_right (Nat.add_le_add x.bounded y.bounded) 1⟩

/-- Scan accounting for one callback evaluation plus a fixed cell/loop charge per item. -/
def visits (p : α → Work k β) : List α → ℕ
  | [] => 1
  | a :: xs => (p a).clock () + 4 + visits p xs

theorem visits_le (p : α → Work k β) (xs : List α) : visits p xs ≤ 1 + xs.length*(k+4) := by
  induction xs with
  | nil => simp [visits]
  | cons a xs ih =>
    have := (p a).bounded
    simp only [visits,List.length_cons,Nat.succ_mul]
    omega

def scanBound (n k : ℕ) := 1+n*(k+4)

def select (xs : Rows α n) (p : α → Work k Bool) : Work (scanBound n k) (Rows α n) :=
  ⟨⟨xs.items.filter (fun a => (p a).value), List.length_filter_le _ _ |>.trans xs.size_le⟩,
   fun _ => visits p xs.items, (visits_le _ _).trans (by unfold scanBound; gcongr; exact xs.size_le)⟩

def transform (xs : Rows α n) (f : α → Work k β) : Work (scanBound n k) (Rows β n) :=
  ⟨⟨xs.items.map (fun a => (f a).value),by simpa using xs.size_le⟩,
   fun _ => visits f xs.items, (visits_le _ _).trans (by unfold scanBound; gcongr; exact xs.size_le)⟩

/-- Early termination on a successful test. -/
def anyClock (p : α → Work k Bool) : List α → ℕ
  | [] => 1
  | a :: xs => (p a).clock () + 4 + (if (p a).value then 0 else anyClock p xs)

theorem anyClock_le (p : α → Work k Bool) (xs : List α) : anyClock p xs ≤ visits p xs := by
  induction xs with
  | nil => simp [anyClock,visits]
  | cons a xs ih => simp only [visits,anyClock]; split <;> omega

def anyRow (xs : Rows α n) (p : α → Work k Bool) : Work (scanBound n k) Bool :=
  ⟨xs.items.any (fun a => (p a).value), fun _ => anyClock p xs.items,
   (anyClock_le _ _).trans ((visits_le _ _).trans (by unfold scanBound; gcongr; exact xs.size_le))⟩

def member [DecidableEq α] (xs : Rows α n) (a : α) :=
  anyRow xs fun b => pay 1 (decide (b = a))

theorem member_value [DecidableEq α] (xs : Rows α n) (a : α) :
    (member xs a).value = decide (a ∈ xs.items) := by
  apply Bool.eq_iff_iff.mpr
  simp [member,anyRow,pay]

theorem member_true [DecidableEq α] (xs : Rows α n) (a : α) :
    (member xs a).value = true ↔ a ∈ xs.items := by simp [member_value]

def tabulate (n : ℕ) (p : Fin n → Work k α) : Work (scanBound n k) (Vector α n) :=
  ⟨Vector.ofFn fun i => (p i).value, fun _ => visits p (List.finRange n),
    by simpa [scanBound] using visits_le p (List.finRange n)⟩

def indices (n : ℕ) : Rows (Fin n) n := ⟨List.finRange n,by simp⟩

def nullRows (n : ℕ) : Rows α n := ⟨[],by simp⟩

def minimum [Min α] (xs : Rows α n) : Work (scanBound n 2) (Option α) :=
  ⟨xs.items.min?,fun _ => 1+xs.items.length*6,by exact Nat.add_le_add_left (Nat.mul_le_mul_right 6 xs.size_le) 1⟩

/-- `List.dedup` keeps the last occurrence. Membership costs at most one scan per row. -/
def dedupClock [DecidableEq α] : List α → ℕ
  | [] => 1
  | a :: xs => dedupClock xs + anyClock (fun b => pay 1 (decide (b = a))) xs.dedup + 4

theorem dedupClock_le [DecidableEq α] (xs : List α) (n) (h : xs.length ≤ n) :
    dedupClock xs ≤ 1 + xs.length*(scanBound n 1+4) := by
  induction xs with
  | nil => simp [dedupClock]
  | cons a xs ih =>
    have hs : xs.length ≤ n := by simp at h; omega
    let p := fun b => pay 1 (decide (b = a))
    have len : xs.dedup.length ≤ n := (List.dedup_sublist xs).length_le.trans hs
    have hc : anyClock p xs.dedup ≤ scanBound n 1 :=
      (anyClock_le _ _).trans ((visits_le _ _).trans (by unfold scanBound; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))
    have := ih hs
    simp only [dedupClock,List.length_cons,Nat.succ_mul]
    change dedupClock xs + anyClock p xs.dedup + 4 ≤ _
    omega

def unique [DecidableEq α] (xs : Rows α n) : Work (1+n*(scanBound n 1+4)) (Rows α n) :=
  ⟨⟨xs.items.dedup,(List.dedup_sublist _).length_le.trans xs.size_le⟩,
    fun _ => dedupClock xs.items,(dedupClock_le _ _ xs.size_le).trans (by gcongr; exact xs.size_le)⟩

end MathPapers.Combinatorics.BKWMachine
