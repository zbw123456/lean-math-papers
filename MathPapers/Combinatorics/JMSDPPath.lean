import MathPapers.Combinatorics.BKWMachine
import Mathlib.Data.List.Basic

/-! A cyclic constraint solver. Paths with identical last values are interchangeable. -/
namespace MathPapers.Combinatorics.JMSDPPath
variable {α : Type*}

abbrev Path (α : Type*) := ℕ → α

def put (p : Path α) (t : ℕ) (x : α) : Path α := fun i => if i=t then x else p i

def Prefix (L : ℕ → List α) (step : ℕ → α → α → Bool)
    (a : α) (t : ℕ) (p : Path α) :=
  p 0 = a ∧ (∀ i ≤ t, p i ∈ L i) ∧ ∀ i < t, step i (p i) (p (i+1)) = true

variable (L : ℕ → List α) (step : ℕ → α → α → Bool) (a : α)

def extend (t : ℕ) (prev : List (Path α)) (x : α) : Option (Path α) :=
  (prev.find? (fun p => step t (p t) x)).map fun p => put p (t+1) x

def scan : ℕ → List (Path α)
  | 0 => [fun _ => a]
  | t+1 =>
    let prev := scan t
    (L (t+1)).filterMap (extend step t prev)

theorem grow {p : Path α} {t x} (ok : Prefix L step a t p) (mem : x ∈ L (t+1))
    (link : step t (p t) x = true) : Prefix L step a (t+1) (put p (t+1) x) := by
  refine ⟨by simp [put,ok.1],fun i hi => ?_,fun i hi => ?_⟩
  · by_cases eq : i = t+1
    · simpa [put,eq] using mem
    · simpa [put,eq] using ok.2.1 i (by omega)
  · by_cases eq : i=t
    · subst i
      simpa [put] using link
    · simpa [put,show i ≠ t+1 by omega,eq] using ok.2.2 i (by omega)

theorem sound (start : a ∈ L 0) {t p} (mem : p ∈ scan L step a t) : Prefix L step a t p := by
  induction t generalizing p with
  | zero =>
    simp [scan] at mem
    subst p
    exact ⟨rfl,fun i hi => by simpa [show i=0 by omega] using start,fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    have chk := List.find?_some found
    exact grow L step a (ih (List.mem_of_find?_eq_some found)) hx chk

theorem complete {t p} (ok : Prefix L step a t p) :
    ∃ q ∈ scan L step a t, q t = p t := by
  induction t with
  | zero => exact ⟨fun _ => a,by simp [scan],ok.1.symm⟩
  | succ t ih =>
    obtain ⟨q,hq,last⟩ := ih ⟨ok.1,fun i h => ok.2.1 i (by omega),fun i h => ok.2.2 i (by omega)⟩
    have link : step t (q t) (p (t+1)) = true := by rw [last]; exact ok.2.2 t (by omega)
    cases h : (scan L step a t).find? (fun r => step t (r t) (p (t+1))) with
    | none => exact (List.find?_eq_none.mp h q hq link).elim
    | some r =>
      refine ⟨put r (t+1) (p (t+1)),List.mem_filterMap.mpr ?_,by simp [put]⟩
      exact ⟨p (t+1),ok.2.1 _ le_rfl,by simp [extend,h]⟩

end MathPapers.Combinatorics.JMSDPPath
