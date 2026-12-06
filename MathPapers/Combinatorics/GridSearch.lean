import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.BigOperators.Fin

/-! A finite exhaustive witness search for the question in §10. The grid lists may contain
repetitions. The user-supplied test can be evaluated on each candidate. -/
open scoped BigOperators
open MvPolynomial

namespace MathPapers.Combinatorics.AlonSearch

variable {R : Type*}

def gridPoints : (n : ℕ) → (Fin n → List R) → List (Fin n → R)
  | 0, _ => [Fin.elim0]
  | n+1, S => (S 0).flatMap fun a =>
      (gridPoints n (fun i => S i.succ)).map (fun x => Fin.cons a x)

theorem mem_gridPoints {n : ℕ} (S : Fin n → List R) (x : Fin n → R) :
    x ∈ gridPoints n S ↔ ∀ i, x i ∈ S i := by
  induction n with
  | zero => simp [gridPoints, Subsingleton.elim x (Fin.elim0 : Fin 0 → R)]
  | succ n ih =>
    simp only [gridPoints, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      exact Fin.forall_fin_succ.mpr ⟨ha, (ih _ y).mp hy⟩
    · intro hx
      exact ⟨x 0, hx 0, Fin.tail x, (ih _ _).mpr (fun i => hx i.succ), Fin.cons_self_tail x⟩

theorem gridPoints_length {n : ℕ} (S : Fin n → List R) :
    (gridPoints n S).length = ∏ i, (S i).length := by
  induction n with
  | zero => simp [gridPoints]
  | succ n ih =>
    rw [Fin.prod_univ_succ, gridPoints]
    generalize S 0 = L
    induction L with
    | nil => simp
    | cons a L h =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      rw [h, ih, Nat.succ_mul, Nat.add_comm]

def findWitness {n : ℕ} (S : Fin n → List R) (test : (Fin n → R) → Bool) :
    Option (Fin n → R) := (gridPoints n S).find? test

theorem findWitness_sound {n : ℕ} (S : Fin n → List R) (test : (Fin n → R) → Bool)
    {x : Fin n → R} (h : findWitness S test = some x) : (∀ i, x i ∈ S i) ∧ test x = true :=
  ⟨(mem_gridPoints S x).mp (List.mem_of_find?_eq_some h), List.find?_some h⟩

theorem findWitness_complete {n : ℕ} (S : Fin n → List R) (test : (Fin n → R) → Bool)
    {x : Fin n → R} (hx : ∀ i, x i ∈ S i) (ht : test x = true) :
    ∃ y, findWitness S test = some y := by
  cases h : findWitness S test with
  | some y => exact ⟨y, rfl⟩
  | none => exact False.elim (List.find?_eq_none.mp h x ((mem_gridPoints S x).mpr hx) ht)

/-- For a decidable coefficient domain, the supplied test can be used as a computational
presentation of evaluating a polynomial (for instance, directly on its input formula). -/
theorem search_of_top_coefficient [CommRing R] [IsDomain R] [DecidableEq R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (t : Fin n →₀ ℕ) (hc : f.coeff t ≠ 0)
    (hd : f.totalDegree = t.degree) (S : Fin n → List R) (hS : ∀ i, t i < (S i).toFinset.card)
    (test : (Fin n → R) → Bool) (ht : ∀ x, test x = true ↔ eval x f ≠ 0) :
    ∃ x, findWitness S test = some x ∧ (∀ i, x i ∈ S i) ∧ eval x f ≠ 0 := by
  obtain ⟨x, hx, hv⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f t hc hd _ hS
  obtain ⟨y, hy⟩ := findWitness_complete S test (x := x) (fun i => List.mem_toFinset.mp (hx i))
    ((ht x).mpr hv)
  obtain ⟨hys, hyt⟩ := findWitness_sound S test hy
  exact ⟨y, hy, hys, (ht y).mp hyt⟩

theorem boolean_grid_length (n : ℕ) :
    (gridPoints n (fun _ => [false, true])).length = 2^n := by simp [gridPoints_length]

end MathPapers.Combinatorics.AlonSearch
