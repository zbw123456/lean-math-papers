import MathPapers.Combinatorics.VandermondeCoefficient
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Alon's Proposition 4.2

Sums of pairwise distinct representatives from finite sets of distinct sizes.
The proof uses the local Lemma 4.4 coefficient identity and Theorem 4.1.
-/

open scoped BigOperators
open MvPolynomial
open MathPapers.Combinatorics.AlonRestricted
open MathPapers.Combinatorics.AlonVandermonde

namespace MathPapers.Combinatorics.AlonDistinct

/-- Sums of injective selections from a finite family of sets. -/
noncomputable def distinctSums {R : Type*} [AddCommMonoid R] {n : ℕ}
    (A : Fin n → Finset R) : Finset R := by
  classical
  exact ((Fintype.piFinset A).filter Function.Injective).image (fun v => ∑ i, v i)

theorem mem_distinctSums {R : Type*} [AddCommMonoid R] {n : ℕ}
    (A : Fin n → Finset R) (z : R) :
    z ∈ distinctSums A ↔ ∃ v : Fin n → R,
      (∀ i, v i ∈ A i) ∧ Function.Injective v ∧ ∑ i, v i = z := by
  classical
  simp only [distinctSums, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, ⟨hv, hi⟩, hz⟩
    exact ⟨v, hv, hi, hz⟩
  · rintro ⟨v, hv, hi, hz⟩
    exact ⟨v, ⟨hv, hi⟩, hz⟩

theorem distinctSums_eq_restrictedSums {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (A : Fin n → Finset R) :
    distinctSums A = restrictedSums A (vandermondePolynomial n R) := by
  classical
  ext z
  simp only [mem_distinctSums, mem_restrictedSums, vandermondePolynomial_eval_ne_zero]

/-- Distinct nonnegative integers have sum at least `0 + ... + (card - 1)`. -/
theorem choose_card_le_sum (S : Finset ℕ) : S.card.choose 2 ≤ ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | @step a S hlt ih =>
    have ha : a ∉ S := by intro h; exact (Nat.lt_irrefl a) (hlt a h)
    have hcard : S.card ≤ a := by
      calc
        S.card ≤ (Finset.range a).card := Finset.card_le_card (fun x hx => Finset.mem_range.mpr (hlt x hx))
        _ = a := Finset.card_range a
    rw [Finset.card_insert_of_not_mem ha, Finset.sum_insert ha, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    change S.card + S.card.choose 2 ≤ a + ∑ x ∈ S, x
    omega

theorem choose_le_sum_of_injective {n : ℕ} (c : Fin n → ℕ)
    (hc : Function.Injective c) : n.choose 2 ≤ ∑ i, c i := by
  classical
  have h := choose_card_le_sum (Finset.univ.image c)
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin,
    Finset.sum_image (fun i _ j _ he => hc he)] at h
  exact h

theorem factorial_cast_ne_zero {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd k.factorial p).mp hz
  exact (Nat.not_le_of_lt hk) (hp.dvd_factorial.mp hd)

/-- Distinct exponents below `p` and `m < p` make Lemma 4.4 nonzero modulo `p`. -/
theorem vandermonde_coeff_ne_zero {p n : ℕ} (hp : p.Prime)
    (c : Fin n → ℕ) (m : ℕ) (hsum : ∑ i, c i = m + n.choose 2)
    (hc : Function.Injective c) (hcp : ∀ i, c i < p) (hm : m < p) :
    coeff (exponent c) ((linearSum : MvPolynomial (Fin n) (ZMod p)) ^ m *
      vandermondePolynomial n (ZMod p)) ≠ 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hfac : ∀ i, ((c i).factorial : ZMod p) ≠ 0 := fun i => factorial_cast_ne_zero hp (hcp i)
  rw [vandermonde_coeff_formula c m hsum hfac]
  apply mul_ne_zero
  · exact div_ne_zero (factorial_cast_ne_zero hp hm)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hfac i))
  · rw [← Matrix.det_vandermonde]
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply hc
    have he := (ZMod.natCast_eq_natCast_iff' (c i) (c j) p).mp hij
    simpa only [Nat.mod_eq_of_lt (hcp i), Nat.mod_eq_of_lt (hcp j)] using he

/-- Proposition 4.2 with the exponent and degree equation made explicit. -/
theorem distinct_sum_card_lower_bound {p n : ℕ} (hp : p.Prime)
    (A : Fin n → Finset (ZMod p)) (c : Fin n → ℕ) (m : ℕ)
    (hsize : ∀ i, (A i).card = c i + 1) (hc : Function.Injective c)
    (hsum : ∑ i, c i = m + n.choose 2) (hm : m < p) :
    m + 1 ≤ (distinctSums A).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hcp : ∀ i, c i < p := by
    intro i
    have hi := Finset.card_le_univ (A i)
    rw [hsize i, ZMod.card] at hi
    omega
  have hcoeff := vandermonde_coeff_ne_zero hp c m hsum hc hcp hm
  have hupper := vandermondePolynomial_totalDegree_le n (ZMod p)
  have hsupport : (exponent c).degree ≤
      ((linearSum : MvPolynomial (Fin n) (ZMod p)) ^ m *
        vandermondePolynomial n (ZMod p)).totalDegree :=
    le_totalDegree (mem_support_iff.mpr hcoeff)
  have hpower : ((linearSum : MvPolynomial (Fin n) (ZMod p)) ^ m).totalDegree ≤ m := by
    calc
      _ ≤ m * (linearSum : MvPolynomial (Fin n) (ZMod p)).totalDegree := totalDegree_pow _ _
      _ ≤ m * 1 := Nat.mul_le_mul_left m linearSum_totalDegree_le
      _ = m := Nat.mul_one m
  have hmul := (totalDegree_mul ((linearSum : MvPolynomial (Fin n) (ZMod p)) ^ m)
    (vandermondePolynomial n (ZMod p))).trans (Nat.add_le_add_right hpower _)
  have hdegree : (vandermondePolynomial n (ZMod p)).totalDegree = n.choose 2 := by
    rw [exponent_degree, hsum] at hsupport
    omega
  have htarget : (exponent c).degree - (vandermondePolynomial n (ZMod p)).totalDegree = m := by
    rw [exponent_degree, hdegree, hsum, Nat.add_sub_cancel]
  have hbound := (theorem_4_1 hp A (vandermondePolynomial n (ZMod p)) (exponent c)
    (by simpa only [exponent_apply] using hsize)
    (by rw [hdegree, exponent_degree, hsum]; omega)
    (by rw [htarget]; exact hcoeff)).1
  rw [htarget, ← distinctSums_eq_restrictedSums] at hbound
  exact hbound

/-- Alon (1999), Proposition 4.2 (author manuscript pp. 6–7).
Taking `n = k + 1` gives exactly the family indexed from `0` to `k` in the paper. -/
theorem proposition_4_2 {p n : ℕ} (hp : p.Prime) (A : Fin n → Finset (ZMod p))
    (hA : ∀ i, (A i).Nonempty) (hcard : Function.Injective (fun i => (A i).card))
    (hsum : ∑ i, (A i).card ≤ p + (n + 1).choose 2 - 1) :
    (∑ i, (A i).card) - (n + 1).choose 2 + 1 ≤ (distinctSums A).card := by
  let c : Fin n → ℕ := fun i => (A i).card - 1
  have hsize : ∀ i, (A i).card = c i + 1 := by
    intro i
    have hi := Finset.card_pos.mpr (hA i)
    dsimp [c]
    omega
  have hc : Function.Injective c := by
    intro i j hij
    apply hcard
    change (A i).card = (A j).card
    rw [hsize i, hsize j, hij]
  have hmin := choose_le_sum_of_injective c hc
  have htotal : (∑ i, (A i).card) = (∑ i, c i) + n := by
    calc
      _ = ∑ i, (c i + 1) := Finset.sum_congr rfl (fun i _ => hsize i)
      _ = (∑ i, c i) + n := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ]
    simp [Nat.choose_one_right, Nat.add_comm]
  have hdegree : ∑ i, c i = ((∑ i, c i) - n.choose 2) + n.choose 2 :=
    (Nat.sub_add_cancel hmin).symm
  have hm : (∑ i, c i) - n.choose 2 < p := by
    rw [htotal, hchoose] at hsum
    have hp0 := hp.pos
    omega
  have hbound := distinct_sum_card_lower_bound hp A c ((∑ i, c i) - n.choose 2)
    hsize hc hdegree hm
  rw [htotal, hchoose]
  simpa only [Nat.add_sub_add_right] using hbound

end MathPapers.Combinatorics.AlonDistinct
