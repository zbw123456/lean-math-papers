import MathPapers.Combinatorics.AlonTarsi

open MvPolynomial MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Examples.AlonTarsi

/-- The consistently directed cycle on n+3 vertices, with edge i leaving vertex i. -/
def cycle (n : ℕ) : Orientation (Fin (n + 3)) (Fin (n + 3)) where
  tail i := i
  head i := i + 1
  loopless i := by simp

theorem cycle_balance_iff (n : ℕ) (S : Finset (Fin (n + 3))) :
    S ∈ eulerianSubsets (cycle n) ↔ ∀ i, i ∈ S ↔ i + 1 ∈ S := by
  have counts (i : Fin (n + 3)) :
      endpointCount (cycle n).head S (i + 1) = endpointCount (cycle n).tail S (i + 1) ↔
        (i ∈ S ↔ i + 1 ∈ S) := by
    simp only [endpointCount, cycle, add_left_inj, Finset.filter_eq']
    by_cases hi : i ∈ S <;> by_cases hj : i + 1 ∈ S <;> simp [hi, hj]
  simp only [eulerianSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h i => (counts i).mp (h _), ?_⟩
  intro h v
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n+3), i + 1 = v := ⟨v - 1, sub_add_cancel _ _⟩
  exact (counts i).mpr (h i)

theorem cycle_eulerianSubsets (n : ℕ) :
    eulerianSubsets (cycle n) = {∅, Finset.univ} := by
  ext S
  rw [cycle_balance_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hall (i : Fin (n+3)) : i ∈ S ↔ 0 ∈ S := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact (Fin.coeSucc_eq_succ ▸ h i.castSucc).symm.trans ih
    by_cases hz : 0 ∈ S
    · exact Or.inr (Finset.eq_univ_of_forall (fun i => (hall i).mpr hz))
    · exact Or.inl (Finset.eq_empty_iff_forall_not_mem.mpr (fun i hi => hz ((hall i).mp hi)))
  · rintro (rfl | rfl) i <;> simp

theorem cycle_coefficient (n : ℕ) :
    coeff (exponentVector (cycle n).tail Finset.univ) (orientationPolynomial (cycle n)) =
      1 + (-1 : ℤ) ^ (n + 3) := by
  rw [orientation_coefficient, ← eulerian_sign_sum, cycle_eulerianSubsets]
  simp [Finset.univ_nonempty.ne_empty.symm]

theorem even_cycle_coefficient {n : ℕ} (h : Even (n + 3)) :
    coeff (exponentVector (cycle n).tail Finset.univ) (orientationPolynomial (cycle n)) = 2 := by
  rw [cycle_coefficient, h.neg_one_pow]
  decide

theorem odd_cycle_coefficient {n : ℕ} (h : Odd (n + 3)) :
    coeff (exponentVector (cycle n).tail Finset.univ) (orientationPolynomial (cycle n)) = 0 := by
  rw [cycle_coefficient, h.neg_one_pow]
  decide

theorem even_cycle_lists {n : ℕ} (h : Even (n + 3))
    (L : Fin (n + 3) → Finset ℤ) (hL : ∀ v, (L v).card = 2) :
    ∃ c : Fin (n + 3) → ℤ, (∀ v, c v ∈ L v) ∧
      ∀ u v, (underlying (cycle n)).Adj u v → c u ≠ c v := by
  refine theorem_7_2 (cycle n) ?_ L ?_
  · intro heq
    have he := even_cycle_coefficient h
    rw [orientation_coefficient, heq, sub_self] at he
    exact (by decide : (0 : ℤ) ≠ 2) he
  · intro v
    simp [hL, endpointCount, cycle, Finset.filter_eq']

/-- Only the wrap-around edge of the directed square goes backward in vertex order. -/
theorem square_ordered_coefficient :
    coeff (exponentVector (cycle 1).tail Finset.univ) (orderedPolynomial (cycle 1)) = -2 := by
  rw [ordered_coefficient]
  decide

theorem triangle_same_two_colors :
    ¬ ∃ c : Fin 3 → ℤ, (∀ v, c v ∈ ({0, 1} : Finset ℤ)) ∧
        ∀ u v, (underlying (cycle 0)).Adj u v → c u ≠ c v := by
  rintro ⟨c, hc, hp⟩
  have step (i : Fin 3) : c i ≠ c (i + 1) := hp _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have h01 : c 0 ≠ c 1 := step 0
  have h12 : c 1 ≠ c 2 := step 1
  have h20 : c 2 ≠ c 0 := step 2
  have bits (i : Fin 3) : c i = 0 ∨ c i = 1 := by simpa using hc i
  rcases bits 0 with h | h <;> rcases bits 1 with k | k <;> rcases bits 2 with l | l <;> simp_all

theorem edgeless_counts {V : Type*} [Fintype V] [DecidableEq V] (D : Orientation V (Fin 0)) :
    evenCount D = 1 ∧ oddCount D = 0 := by
  have h : eulerianSubsets D = {∅} := by
    ext S
    have hs : S = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun i => Fin.elim0 i)
    simp [hs, eulerianSubsets, endpointCount]
    exact Subsingleton.elim _ _
  rw [evenCount, oddCount, h]
  decide

/-- Two disjoint directed triangles, including their disconnected union among the even subgraphs. -/
def twoTriangles : Orientation (Bool × Fin 3) (Bool × Fin 3) where
  tail := id
  head e := (e.1, e.2 + 1)
  loopless e h := (cycle 0).loopless e.2 (congrArg Prod.snd h)

theorem disconnected_balanced_union :
    Finset.univ ∈ eulerianSubsets twoTriangles ∧ evenCount twoTriangles = 2 ∧ oddCount twoTriangles = 2 := by
  decide

end MathPapers.Examples.AlonTarsi
