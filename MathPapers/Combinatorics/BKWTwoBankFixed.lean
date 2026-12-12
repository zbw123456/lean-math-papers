import MathPapers.Combinatorics.BKWSupportLists

/-! A monotone selection on a finite palette and a bounded fixed
point iteration. The bound counts entries, not the values of labels. -/
namespace MathPapers.Combinatorics.BKWTwoBankFixed
open Finset
variable {n : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def lower (A : Finset ℕ) (u : ℕ) := A.filter (fun v => v≤u)

def project (A : Finset ℕ) (u : ℕ) :=
  if h : (lower A u).Nonempty then (lower A u).max' h
  else if g : A.Nonempty then A.min' g else 0

theorem project_mem (A : Finset ℕ) (g : A.Nonempty) (u) : project A u∈A := by
  unfold project
  split
  · exact (mem_filter.mp (max'_mem ..)).1
  · exact min'_mem ..

theorem project_fix (A : Finset ℕ) (u) (h : u∈A) : project A u=u := by
  have a : u∈lower A u := mem_filter.mpr ⟨h,le_rfl⟩
  rw [project,dif_pos (show (lower A u).Nonempty from ⟨u,a⟩)]
  exact le_antisymm (mem_filter.mp (max'_mem (lower A u) ⟨u,a⟩)).2 (le_max' _ _ a)

theorem project_mono (A : Finset ℕ) : Monotone (project A) := by
  intro u v le
  by_cases hu : (lower A u).Nonempty
  · have sub : lower A u ⊆ lower A v := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩
    rw [project,dif_pos hu,project,dif_pos (hu.mono sub)]
    exact le_max' _ _ (sub (max'_mem ..))
  rw [project,dif_neg hu]
  split
  · rename_i h
    exact min'_le _ _ (project_mem A h v)
  · exact Nat.zero_le _

def orbit (F : (Fin n → ℕ) → Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | k+1 => F (orbit F k)

def height (A : Fin n → Finset ℕ) (f : Fin n → ℕ) := ∑ x, (lower (A x) (f x)).card

def budget (A : Fin n → Finset ℕ) := ∑ x, (A x).card

theorem height_le (A : Fin n → Finset ℕ) (f) : height A f≤budget A :=
  sum_le_sum (fun _ _ => card_le_card (filter_subset _ _))

theorem growth (A : Fin n → Finset ℕ) (f g : Fin n → ℕ) (le : f≤g)
    (allowed : ∀ x, g x∈A x) (ne : f≠g) : height A f < height A g := by
  have sub (x) : lower (A x) (f x) ⊆ lower (A x) (g x) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans (le x)⟩
  have exists_ne : ∃ x, f x≠g x := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨x,hx⟩ := exists_ne
  apply sum_lt_sum (fun x _ => card_le_card (sub x))
  refine ⟨x,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub x,?_⟩)⟩
  intro eq
  have h : g x∈lower (A x) (f x) := by rw [eq]; exact mem_filter.mpr ⟨allowed x,le_rfl⟩
  exact hx (le_antisymm (le x) (mem_filter.mp h).2)

theorem stable (A : Fin n → Finset ℕ) (F : (Fin n → ℕ) → Fin n → ℕ)
    (mono : Monotone F) (allowed : ∀ f x, F f x∈A x) :
    orbit F (budget A) = F (orbit F (budget A)) := by
  have inc (k) : orbit F k≤orbit F (k+1) := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih => exact mono ih
  have step (k) (ne : orbit F k≠F (orbit F k)) : k+1≤height A (orbit F (k+1)) := by
    induction k with
    | zero => exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
        (growth A _ _ (inc 0) (allowed _) ne))
    | succ k ih =>
      have prev : orbit F k≠F (orbit F k) := fun eq => ne (congrArg F eq)
      exact Nat.succ_le_of_lt ((ih prev).trans_lt (growth A _ _ (inc _) (allowed _) ne))
  by_contra bad
  exact Nat.not_succ_le_self _ ((step _ bad).trans (height_le _ _))

end MathPapers.Combinatorics.BKWTwoBankFixed
