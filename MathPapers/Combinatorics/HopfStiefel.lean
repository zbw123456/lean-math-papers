import MathPapers.Combinatorics.CauchyDavenportPolynomial

/-! # Alon (1999), §5, equation (8) and the polynomial argument for Theorem 5.1 -/

open scoped Pointwise
open MvPolynomial
open MathPapers.Combinatorics.Alon

namespace MathPapers.Combinatorics.AlonHopfStiefel

/-- Test the top-degree exponents (n-k,k) lying below the two grid sizes. -/
def hopfStiefelCondition (p r s n : ℕ) : Prop :=
  ∀ k : Fin (n + 1), n - k.val < r → k.val < s → p ∣ n.choose k.val

def decidableCondition (p r s n : ℕ) : Decidable (hopfStiefelCondition p r s n) := by
  unfold hopfStiefelCondition
  infer_instance

attribute [instance] decidableCondition

/-- The paper's strict lower endpoint is a signed difference. Indices k>n have zero coefficient. -/
theorem condition_iff_eq_eight (p r s n : ℕ) :
    hopfStiefelCondition p r s n ↔
      ∀ k : ℕ, (n : ℤ) - r < k → k < s → p ∣ n.choose k := by
  constructor
  · intro h k hlow hhigh
    by_cases hk : k ≤ n
    · exact h ⟨k, by omega⟩ (by dsimp; omega) hhigh
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
      exact dvd_zero _
  · intro h k hr hs
    have hk := k.isLt
    exact h k.val (by omega) hs

/-- With the binomial coefficient extended by zero for negative indices, this is (8)
literally over the integers, including negative values of the endpoint n-r. -/
theorem condition_iff_integer_indices (p r s n : ℕ) :
    hopfStiefelCondition p r s n ↔
      ∀ k : ℤ, (n : ℤ) - r < k → k < s → p ∣ (if k < 0 then 0 else n.choose k.toNat) := by
  rw [condition_iff_eq_eight]
  constructor
  · intro h k hlo hhi
    cases k with
    | ofNat k => simpa using h k hlo (Int.ofNat_lt.mp hhi)
    | negSucc k => simp
  · intro h k hlo hhi
    simpa using h k hlo (by exact_mod_cast hhi)

theorem condition_at_sum_pred (p r s : ℕ) : hopfStiefelCondition p r s (r + s - 1) := by
  intro k hr hs
  omega

/-- The least admissible degree. For positive grid sizes and prime p it is positive;
allowing degree zero also gives a uniform extension to empty inputs. -/
def beta (p r s : ℕ) : ℕ :=
  Nat.find (p := hopfStiefelCondition p r s) ⟨_, condition_at_sum_pred p r s⟩

theorem beta_spec (p r s : ℕ) : hopfStiefelCondition p r s (beta p r s) :=
  Nat.find_spec _

theorem beta_le_of_condition {p r s n : ℕ} (h : hopfStiefelCondition p r s n) :
    beta p r s ≤ n := Nat.find_min' _ h

/-- Finite certificates for evaluating the least degree by kernel reduction. -/
theorem beta_eq_iff (p r s m : ℕ) : beta p r s = m ↔
    hopfStiefelCondition p r s m ∧ ∀ i : Fin m, ¬ hopfStiefelCondition p r s i := by
  rw [beta, Nat.find_eq_iff]
  exact and_congr_right fun _ => ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem beta_le_sum_pred (p r s : ℕ) : beta p r s ≤ r + s - 1 :=
  beta_le_of_condition (condition_at_sum_pred p r s)

theorem witness_of_lt_beta {p r s n : ℕ} (hn : n < beta p r s) :
    ∃ k ≤ n, n - k < r ∧ k < s ∧ ¬ p ∣ n.choose k := by
  have h : ¬hopfStiefelCondition p r s n := fun good => (Nat.not_le_of_gt hn) (beta_le_of_condition good)
  unfold hopfStiefelCondition at h
  push_neg at h
  obtain ⟨k, hr, hs, hcoeff⟩ := h
  exact ⟨k, Nat.le_of_lt_succ k.isLt, hr, hs, hcoeff⟩

/-- In a nonempty grid, both endpoint coefficients are 1. -/
theorem max_le_beta {p r s : ℕ} (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) :
    max r s ≤ beta p r s := by
  let n := beta p r s
  have h := (condition_iff_eq_eight p r s n).mp (beta_spec p r s)
  change max r s ≤ n
  apply max_le
  · by_contra! ht
    have h0 := h 0 (by omega) hs
    exact hp.not_dvd_one (by simpa using h0)
  · by_contra! ht
    have hn := h n (by omega) ht
    exact hp.not_dvd_one (by simpa using hn)

theorem beta_isLeast_positive {p r s : ℕ} (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) :
    IsLeast {n : ℕ | 0 < n ∧ hopfStiefelCondition p r s n} (beta p r s) := by
  have h := max_le_beta hp hr hs
  exact ⟨⟨by omega, beta_spec p r s⟩, fun _ hn => beta_le_of_condition hn.2⟩

theorem beta_at_characteristic {p : ℕ} (hp : p.Prime) : beta p p p = p := by
  apply le_antisymm
  · apply beta_le_of_condition
    intro k hlo hhi
    exact hp.dvd_choose_self (by omega) hhi
  · simpa using max_le_beta hp hp.pos hp.pos

theorem beta_empty (p t : ℕ) : beta p 0 t = 0 ∧ beta p t 0 = 0 := by
  constructor <;> apply Nat.eq_zero_of_le_zero <;> apply beta_le_of_condition <;>
    intro k hr hs <;> omega

theorem beta_singleton {p t : ℕ} (hp : p.Prime) (ht : 0 < t) :
    beta p 1 t = t ∧ beta p t 1 = t := by
  have hl := max_le_beta hp (by decide : 0 < 1) ht
  have hr := max_le_beta hp ht (by decide : 0 < 1)
  have ul := beta_le_sum_pred p 1 t
  have ur := beta_le_sum_pred p t 1
  omega

/-- Read the coefficient with the y-index k, using Pascal's recursion and binomial symmetry. -/
theorem grid_top_coeff {K : Type*} [Field K] (S : Finset K) {k : ℕ} (hk : k ≤ S.card) :
    coeff (exponent (S.card - k) k) (sumPolynomial S) = (S.card.choose k : K) := by
  rw [sumPolynomial_top_coeff _ _ _ (Nat.sub_add_cancel hk), Nat.sub_add_cancel hk, Nat.choose_symm hk]

theorem grid_top_coeff_ne_zero {p : ℕ} {K : Type*} [Field K] [CharP K p]
    (S : Finset K) {k : ℕ} (hk : k ≤ S.card) (hnd : ¬ p ∣ S.card.choose k) :
    coeff (exponent (S.card - k) k) (sumPolynomial S) ≠ 0 := by
  rw [grid_top_coeff S hk, ne_eq, CharP.cast_eq_zero_iff K p]
  exact hnd

/-- Theorem 1.2 on the grid A × B over a field of characteristic p. -/
theorem field_sum_bound {p : ℕ} {K : Type*} [Field K] [CharP K p] [DecidableEq K]
    (A B : Finset K) : beta p A.card B.card ≤ (A + B).card := by
  by_contra! hlt
  let S := A + B
  obtain ⟨k, hk, hr, hs, hnd⟩ := witness_of_lt_beta hlt
  have hc := grid_top_coeff_ne_zero S hk hnd
  have he : (sumPolynomial S).totalDegree = (exponent (S.card - k) k).degree := by
    apply le_antisymm
    · rw [exponent_degree, Nat.sub_add_cancel hk]
      exact sumPolynomial_totalDegree_le S
    · exact le_totalDegree (mem_support_iff.mpr hc)
  let grid : Bool → Finset K := fun i => if i then B else A
  have hg : ∀ i, (exponent (S.card - k) k) i < (grid i).card := by
    intro i
    cases i
    · simpa [exponent, grid, S] using hr
    · simpa [exponent, grid] using hs
  obtain ⟨v, hv, hvnz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    _ _ hc he grid hg
  exact hvnz (sumPolynomial_eval_zero S v (Finset.mem_add.mpr ⟨_, hv false, _, hv true, rfl⟩))

end MathPapers.Combinatorics.AlonHopfStiefel
