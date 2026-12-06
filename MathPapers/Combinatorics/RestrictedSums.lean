import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Alon's polynomial bound for restricted sums

Theorem 4.1 of Alon (1999), author manuscript pp. 5–6. The proof uses the
Combinatorial Nullstellensatz, a list of roots with repetitions, and preservation
of the top-degree coefficient. No existing sumset bound is used.
-/

open scoped BigOperators
open MvPolynomial

namespace MathPapers.Combinatorics.AlonRestricted

/-- The linear form adding all coordinates. -/
noncomputable def linearSum {σ R : Type*} [Fintype σ] [CommRing R] :
    MvPolynomial σ R := ∑ i, X i

theorem linearSum_totalDegree_le {σ R : Type*} [Fintype σ]
    [CommRing R] [Nontrivial R] : (linearSum : MvPolynomial σ R).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  simp [totalDegree_X]

theorem linearSum_eval {σ R : Type*} [Fintype σ] [CommRing R] (v : σ → R) :
    eval v linearSum = ∑ i, v i := by
  simp [linearSum, eval_sum]

/-- The finite set of sums of grid points where the restriction polynomial is nonzero. -/
noncomputable def restrictedSums {σ R : Type*} [Fintype σ] [CommRing R]
    (A : σ → Finset R) (h : MvPolynomial σ R) : Finset R := by
  classical
  exact ((Fintype.piFinset A).filter (fun v => eval v h ≠ 0)).image (fun v => ∑ i, v i)

theorem mem_restrictedSums {σ R : Type*} [Fintype σ] [CommRing R]
    (A : σ → Finset R) (h : MvPolynomial σ R) (z : R) :
    z ∈ restrictedSums A h ↔ ∃ v : σ → R,
      (∀ i, v i ∈ A i) ∧ eval v h ≠ 0 ∧ ∑ i, v i = z := by
  classical
  simp only [restrictedSums, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, ⟨hv, hh⟩, hz⟩
    exact ⟨v, hv, hh, hz⟩
  · rintro ⟨v, hv, hh, hz⟩
    exact ⟨v, ⟨hv, hh⟩, hz⟩

/-- Product of the factors `L - e`; a list retains multiplicities of roots. -/
noncomputable def shiftedProduct {σ R : Type*} [CommRing R]
    (L : MvPolynomial σ R) : List R → MvPolynomial σ R
  | [] => 1
  | e :: es => (L - C e) * shiftedProduct L es

theorem shiftedProduct_totalDegree_le {σ R : Type*} [CommRing R]
    (L : MvPolynomial σ R) (hL : L.totalDegree ≤ 1) (es : List R) :
    (shiftedProduct L es).totalDegree ≤ es.length := by
  induction es with
  | nil => simp [shiftedProduct]
  | cons e es ih =>
    calc
      _ ≤ (L - C e).totalDegree + (shiftedProduct L es).totalDegree :=
        totalDegree_mul _ _
      _ ≤ 1 + es.length := add_le_add ((totalDegree_sub_C_le _ _).trans hL) ih
      _ = (e :: es).length := by simp [Nat.add_comm]

/-- All terms changed by translating the factors have degree strictly below their count. -/
theorem shiftedProduct_sub_pow_totalDegree_lt {σ R : Type*} [CommRing R]
    (L : MvPolynomial σ R) (hL : L.totalDegree ≤ 1) (es : List R)
    (hne : es ≠ []) :
    (shiftedProduct L es - L ^ es.length).totalDegree < es.length := by
  induction es with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    cases es with
    | nil => simp [shiftedProduct]
    | cons f fs =>
      have hi := ih (by simp)
      have hp := shiftedProduct_totalDegree_le L hL (f :: fs)
      have hid : shiftedProduct L (e :: f :: fs) - L ^ (e :: f :: fs).length =
          L * (shiftedProduct L (f :: fs) - L ^ (f :: fs).length) -
            C e * shiftedProduct L (f :: fs) := by
        simp only [shiftedProduct, List.length_cons, pow_succ]
        ring
      rw [hid]
      apply (totalDegree_sub _ _).trans_lt
      apply max_lt
      · exact (totalDegree_mul _ _).trans_lt (by simpa only [List.length_cons, Nat.add_comm 1] using
          (add_lt_add_of_le_of_lt hL hi))
      · apply (totalDegree_mul _ _).trans_lt
        simpa only [totalDegree_C, zero_add, List.length_cons] using Nat.lt_succ_of_le hp

/-- Translation of linear factors preserves the coefficient in the maximal allowed degree. -/
theorem shiftedProduct_top_coeff {σ R : Type*} [CommRing R]
    (L h : MvPolynomial σ R) (hL : L.totalDegree ≤ 1) (es : List R)
    (t : σ →₀ ℕ) (ht : es.length + h.totalDegree = t.degree) :
    coeff t (h * shiftedProduct L es) = coeff t (L ^ es.length * h) := by
  cases es with
  | nil => simp [shiftedProduct]
  | cons e es =>
    have he := shiftedProduct_sub_pow_totalDegree_lt L hL (e :: es) (by simp)
    have hd : (h * (shiftedProduct L (e :: es) - L ^ (e :: es).length)).totalDegree <
        t.degree := by
      apply (totalDegree_mul _ _).trans_lt
      rw [← ht, Nat.add_comm (e :: es).length]
      exact Nat.add_lt_add_left he _
    have hz : coeff t (h * (shiftedProduct L (e :: es) - L ^ (e :: es).length)) = 0 :=
      coeff_eq_zero_of_totalDegree_lt hd
    rw [mul_sub, mul_comm h (L ^ _), coeff_sub] at hz
    exact sub_eq_zero.mp hz

theorem shiftedProduct_eval_zero {σ R : Type*} [CommRing R]
    (L : MvPolynomial σ R) (es : List R) (v : σ → R)
    (hv : eval v L ∈ es) : eval v (shiftedProduct L es) = 0 := by
  induction es with
  | nil => simp at hv
  | cons e es ih =>
    rcases List.mem_cons.mp hv with he | he
    · simp [shiftedProduct, he]
    · simp [shiftedProduct, ih he]

/-- Pad a finite set to any larger length, allowing repeated zeroes even in a small field. -/
theorem exists_covering_list {R : Type*} [Zero R] (S : Finset R) (m : ℕ)
    (hS : S.card ≤ m) : ∃ es : List R, es.length = m ∧ ∀ z ∈ S, z ∈ es := by
  classical
  refine ⟨S.toList ++ List.replicate (m - S.card) 0, ?_, ?_⟩
  · simp [Nat.add_sub_of_le hS]
  · intro z hz
    exact List.mem_append_left _ (Finset.mem_toList.mpr hz)

/-- Equation (6) of the paper: the auxiliary polynomial vanishes on the entire grid. -/
theorem restricted_product_eval_zero {σ R : Type*} [Fintype σ] [CommRing R]
    (A : σ → Finset R) (h : MvPolynomial σ R) (es : List R)
    (hcover : ∀ z ∈ restrictedSums A h, z ∈ es)
    (v : σ → R) (hv : ∀ i, v i ∈ A i) :
    eval v (h * shiftedProduct linearSum es) = 0 := by
  rw [eval_mul]
  by_cases hh : eval v h = 0
  · simp [hh]
  · have hs : ∑ i, v i ∈ restrictedSums A h :=
      (mem_restrictedSums A h _).mpr ⟨v, hv, hh, rfl⟩
    rw [shiftedProduct_eval_zero linearSum es v (by
      rw [linearSum_eval]
      exact hcover _ hs), mul_zero]

/-- The polynomial argument of Theorem 4.1 works over every integral domain.
The exponent `m` is explicitly nonnegative and its degree equation is a hypothesis. -/
theorem restricted_sum_card_lower_bound {σ R : Type*} [Fintype σ]
    [CommRing R] [IsDomain R] (A : σ → Finset R) (h : MvPolynomial σ R)
    (t : σ →₀ ℕ) (m : ℕ) (hsize : ∀ i, t i < (A i).card)
    (hdegree : m + h.totalDegree = t.degree)
    (hcoeff : coeff t ((linearSum : MvPolynomial σ R) ^ m * h) ≠ 0) :
    m + 1 ≤ (restrictedSums A h).card := by
  classical
  by_contra hbound
  have hsmall : (restrictedSums A h).card ≤ m := by omega
  obtain ⟨es, hlen, hcover⟩ := exists_covering_list (restrictedSums A h) m hsmall
  let Q := h * shiftedProduct linearSum es
  have hQcoeff : coeff t Q ≠ 0 := by
    dsimp [Q]
    rw [shiftedProduct_top_coeff linearSum h linearSum_totalDegree_le es t
      (by simpa [hlen] using hdegree), hlen]
    exact hcoeff
  have hQdegree : Q.totalDegree = t.degree := by
    apply le_antisymm
    · calc
        Q.totalDegree ≤ h.totalDegree + (shiftedProduct linearSum es).totalDegree :=
          totalDegree_mul _ _
        _ ≤ h.totalDegree + es.length :=
          Nat.add_le_add_left (shiftedProduct_totalDegree_le _ linearSum_totalDegree_le es) _
        _ = t.degree := by rw [hlen, Nat.add_comm, hdegree]
    · exact le_totalDegree (mem_support_iff.mpr hQcoeff)
  obtain ⟨v, hv, hnonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    Q t hQcoeff hQdegree A hsize
  exact hnonzero (restricted_product_eval_zero A h es hcover v hv)

/-- Alon (1999), Theorem 4.1, including its conclusion `m < p`.
The finite index type specializes to `Fin (k + 1)` for the paper's variables.
The explicit degree inequality prevents truncated natural subtraction from
admitting a negative exponent. Nonemptiness follows from the cardinal equalities. -/
theorem theorem_4_1 {σ : Type*} [Fintype σ] {p : ℕ} (hp : p.Prime)
    (A : σ → Finset (ZMod p)) (h : MvPolynomial σ (ZMod p)) (c : σ →₀ ℕ)
    (hsize : ∀ i, (A i).card = c i + 1) (hdegree : h.totalDegree ≤ c.degree)
    (hcoeff : coeff c ((linearSum : MvPolynomial σ (ZMod p)) ^
      (c.degree - h.totalDegree) * h) ≠ 0) :
    c.degree - h.totalDegree + 1 ≤ (restrictedSums A h).card ∧
      c.degree - h.totalDegree < p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hbound := restricted_sum_card_lower_bound A h c (c.degree - h.totalDegree)
    (fun i => by rw [hsize i]; exact Nat.lt_succ_self _)
    (Nat.sub_add_cancel hdegree) hcoeff
  refine ⟨hbound, ?_⟩
  have hcard : (restrictedSums A h).card ≤ p := by
    simpa only [ZMod.card] using Finset.card_le_univ (restrictedSums A h)
  omega

end MathPapers.Combinatorics.AlonRestricted
