import MathPapers.Combinatorics.JMSDPPath
import Mathlib.Algebra.Group.Fin.Basic

/-! Close the path with one final test, trying each possible initial state. -/
namespace MathPapers.Combinatorics.JMSDPCycle
open JMSDPPath
variable {α : Type*}

def Closed (L : ℕ → List α) (step : ℕ → α → α → Bool) (t : ℕ) (p : Path α) :=
  Prefix L step (p 0) t p ∧ step t (p t) (p 0) = true

def attempt (L : ℕ → List α) (step : ℕ → α → α → Bool) (t : ℕ) (a : α) :=
  (scan L step a t).find? fun p => step t (p t) a

def solve (L : ℕ → List α) (step : ℕ → α → α → Bool) (t : ℕ) :=
  (L 0).findSome? (attempt L step t)

theorem sound (L : ℕ → List α) (step : ℕ → α → α → Bool) (t : ℕ) {p}
    (h : solve L step t = some p) : Closed L step t p := by
  obtain ⟨a,ha,found⟩ := List.exists_of_findSome?_eq_some h
  unfold attempt at found
  have ok := JMSDPPath.sound L step a ha (List.mem_of_find?_eq_some found)
  unfold Closed
  rw [ok.1]
  have chk := List.find?_some found
  exact ⟨ok,chk⟩

theorem complete (L : ℕ → List α) (step : ℕ → α → α → Bool) (t : ℕ) {p}
    (h : Closed L step t p) : ∃ q, solve L step t = some q := by
  cases eq : solve L step t with
  | some q => exact ⟨q,rfl⟩
  | none =>
    have fail := List.findSome?_eq_none_iff.mp eq (p 0) (h.1.2.1 0 (Nat.zero_le _))
    obtain ⟨q,hq,last⟩ := JMSDPPath.complete L step _ h.1
    exact (List.find?_eq_none.mp fail q hq (by simpa only [last] using h.2)).elim

variable {t : ℕ} (L : Fin (t+1) → List α) (step : Fin (t+1) → α → α → Bool)

def Feasible (p : Fin (t+1) → α) := ∀ i, p i ∈ L i ∧ step i (p i) (p (i+1)) = true

def cycle := (solve (fun i => L i) (fun i => step i) t).map fun p (i : Fin (t+1)) => p i.val

theorem cyclic_sound {p} (h : cycle L step = some p) : Feasible L step p := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := sound _ _ _ hq
  intro i
  have hi : (i.val : Fin (t+1)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have mem := ok.1.2.1 i.val (by omega)
  dsimp only at mem
  rw [hi] at mem
  refine ⟨mem,?_⟩
  dsimp only
  rw [Fin.val_add_one]
  split
  next eq =>
    have e : (t : Fin (t+1)) = Fin.last t := Fin.ext (Nat.mod_eq_of_lt (by omega))
    subst i
    simpa only [e] using ok.2
  next ne =>
    have le : i.val ≠ t := fun eq => ne (Fin.ext eq)
    simpa only [hi] using ok.1.2.2 i.val (by omega)

theorem cyclic_complete {p} (h : Feasible L step p) : ∃ q, cycle L step = some q := by
  let r : Path α := fun i => p i
  have ok : Closed (fun i => L i) (fun i => step i) t r := by
    refine ⟨⟨rfl,fun i _ => (h i).1,fun i _ => ?_⟩,?_⟩
    · simpa only [r,Nat.cast_succ] using (h i).2
    · have eq : (t : Fin (t+1)) + 1 = 0 := by
        rw [←Nat.cast_succ]
        exact Fin.ext (Nat.mod_self _)
      simpa only [r,Nat.cast_zero,eq] using (h t).2
  obtain ⟨q,hq⟩ := complete _ _ _ ok
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨q,hq,rfl⟩⟩

end MathPapers.Combinatorics.JMSDPCycle
