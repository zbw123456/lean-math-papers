import MathPapers.Combinatorics.GeneralRestrictedSums

/-!
# Alon's Theorem 4.6: sums of `s` distinct elements of one set

The proof specializes the local Theorem 4.5 to the constant family. We retain
integer subtraction in the paper-facing statement and treat oversized selections
separately. The empty selection is allowed, with sum zero.
-/

open scoped BigOperators
open MathPapers.Combinatorics.AlonDistinct
open MathPapers.Combinatorics.AlonGeneral

namespace MathPapers.Combinatorics.AlonFixed

/-- Sums of exactly `s` pairwise distinct elements of `A`. -/
noncomputable def distinctSumsOfCard {R : Type*} [AddCommMonoid R]
    (A : Finset R) (s : ℕ) : Finset R := distinctSums (fun _ : Fin s => A)

theorem mem_distinctSumsOfCard {R : Type*} [AddCommMonoid R]
    (A : Finset R) (s : ℕ) (z : R) :
    z ∈ distinctSumsOfCard A s ↔ ∃ v : Fin s → R,
      (∀ i, v i ∈ A) ∧ Function.Injective v ∧ ∑ i, v i = z :=
  mem_distinctSums _ z

/-- The tuple encoding counts the same sums as subsets of cardinality `s`. -/
theorem mem_distinctSumsOfCard_iff_subset {R : Type*} [AddCommMonoid R]
    (A : Finset R) (s : ℕ) (z : R) :
    z ∈ distinctSumsOfCard A s ↔ ∃ B ⊆ A, B.card = s ∧ ∑ x ∈ B, x = z := by
  classical
  rw [mem_distinctSumsOfCard]
  constructor
  · rintro ⟨v, hv, hi, hz⟩
    refine ⟨Finset.univ.image v, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hv i
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.sum_image (fun i _ j _ he => hi he)]
      exact hz
  · rintro ⟨B, hBA, hcard, hz⟩
    let e : B ≃ Fin s := Finset.equivFinOfCardEq hcard
    let v : Fin s → R := fun i => (e.symm i).val
    have hi : Function.Injective v := by
      intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    have himage : Finset.univ.image v = B := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (e.symm i).property
      · intro hx
        refine Finset.mem_image.mpr ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
        simp [v]
    refine ⟨v, fun i => hBA (e.symm i).property, hi, ?_⟩
    rw [← himage, Finset.sum_image (fun i _ j _ he => hi he)] at hz
    exact hz

theorem distinctSumsOfCard_zero {R : Type*} [AddCommMonoid R] (A : Finset R) :
    distinctSumsOfCard A 0 = {0} := by
  classical
  ext z
  simp [mem_distinctSumsOfCard_iff_subset, eq_comm]

theorem distinctSumsOfCard_one {R : Type*} [AddCommMonoid R] (A : Finset R) :
    distinctSumsOfCard A 1 = A := distinctSums_single_family A

theorem distinctSumsOfCard_eq_empty_of_card_lt {R : Type*} [AddCommMonoid R]
    (A : Finset R) {s : ℕ} (hs : A.card < s) : distinctSumsOfCard A s = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨B, hBA, hcard, _⟩ := (mem_distinctSumsOfCard_iff_subset A s z).mp hz
  have hle := Finset.card_le_card hBA
  omega

/-- Selecting all elements gives the unique total sum, even for the empty set. -/
theorem distinctSumsOfCard_card {R : Type*} [AddCommMonoid R] (A : Finset R) :
    distinctSumsOfCard A A.card = {∑ x ∈ A, x} := by
  classical
  ext z
  rw [mem_distinctSumsOfCard_iff_subset, Finset.mem_singleton]
  constructor
  · rintro ⟨B, hBA, hcard, hz⟩
    have he : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
    simpa only [he] using hz.symm
  · intro hz
    exact ⟨A, Finset.Subset.refl A, rfl, hz.symm⟩

/-- Equation (7) for a constant input, valid also beyond the positive range. -/
theorem greedySizes_const {k : ℕ} (a : ℕ) (i : Fin (k + 1)) :
    greedySizes (fun _ : Fin (k + 1) => a) i = a - i.val := by
  refine Fin.induction (by simp [greedySizes_zero]) (fun j ih => ?_) i
  rw [greedySizes_succ, ih]
  change min (a - j.val - 1) a = a - (j.val + 1)
  omega

theorem greedySizes_const_last_pos {k a : ℕ} (h : k + 1 ≤ a) :
    0 < greedySizes (fun _ : Fin (k + 1) => a) (Fin.last k) := by
  rw [greedySizes_const]
  change 0 < a - k
  omega

/-- The sum identity is written without subtraction to make casts to `ℤ` exact. -/
theorem sum_greedySizes_const {k a : ℕ} (h : k + 1 ≤ a) :
    (∑ i, greedySizes (fun _ : Fin (k + 1) => a) i) + (k + 1).choose 2 = (k + 1) * a := by
  have he : (∑ i : Fin (k + 1), (a - i.val + i.val)) = ∑ _ : Fin (k + 1), a := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    omega
  simp_rw [greedySizes_const]
  rw [Finset.sum_add_distrib, MathPapers.Combinatorics.AlonVandermonde.sum_fin_val] at he
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using he

theorem adjacent_choose_sum (s : ℕ) : s.choose 2 + (s + 1).choose 2 = s ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : (s + 1).choose 2 = s + s.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ s 1
    have h2 : (s + 1 + 1).choose 2 = s + 1 + (s + 1).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (s + 1) 1
    change (s + 1).choose 2 + (s + 1 + 1).choose 2 = (s + 1) ^ 2
    nlinarith

/-- The exact integer expression produced by specializing Theorem 4.5. -/
theorem greedy_bound_identity {k a : ℕ} (h : k + 1 ≤ a) :
    (∑ i, (greedySizes (fun _ : Fin (k + 1) => a) i : ℤ)) -
      ((k + 2).choose 2 : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) * a - ((k + 1 : ℕ) : ℤ) ^ 2 + 1 := by
  have hsum : (∑ i, (greedySizes (fun _ : Fin (k + 1) => a) i : ℤ)) +
      ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * a := by
    exact_mod_cast sum_greedySizes_const h
  have hchoose : ((k + 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ) =
      ((k + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast adjacent_choose_sum (k + 1)
  linarith

/-- In the feasible range, specialize the original integer interface of Theorem 4.5. -/
theorem bound_of_le_card {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (s : ℕ) (hs : s ≤ A.card) :
    min (p : ℤ) ((s : ℤ) * A.card - (s : ℤ) ^ 2 + 1) ≤
      ((distinctSumsOfCard A s).card : ℤ) := by
  cases s with
  | zero =>
    rw [distinctSumsOfCard_zero, Finset.card_singleton]
    simpa only [Nat.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add,
      Nat.cast_one] using (min_le_right (p : ℤ) 1)
  | succ k =>
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    have hbound := theorem_4_5 hp (fun _ : Fin (k + 1) => A) (fun _ => hA)
      (fun _ _ _ => le_rfl) (greedySizes_const_last_pos hs)
    rw [greedy_bound_identity hs] at hbound
    exact hbound

/-- For an oversized selection, the paper's integer lower bound is nonpositive. -/
theorem bound_nonpos_of_card_lt {a s : ℕ} (h : a < s) :
    (s : ℤ) * a - (s : ℤ) ^ 2 + 1 ≤ 0 := by
  have hle : (a : ℤ) + 1 ≤ s := by exact_mod_cast h
  have hs : (1 : ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  nlinarith

/-- The integer bound for every finite set and every selection size. -/
theorem fixed_cardinality_bound {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (s : ℕ) :
    min (p : ℤ) ((s : ℤ) * A.card - (s : ℤ) ^ 2 + 1) ≤
      ((distinctSumsOfCard A s).card : ℤ) := by
  by_cases hs : A.card < s
  · rw [distinctSumsOfCard_eq_empty_of_card_lt A hs, Finset.card_empty, Nat.cast_zero]
    exact (min_le_right _ _).trans (bound_nonpos_of_card_lt hs)
  · exact bound_of_le_card hp A s (by omega)

/-- Alon (1999), Theorem 4.6, author manuscript p. 8, attributed there to
Dias da Silva and Hamidoune. The empty selection is explicitly supported. -/
theorem theorem_4_6 {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (_hA : A.Nonempty) (s : ℕ) :
    min (p : ℤ) ((s : ℤ) * A.card - (s : ℤ) ^ 2 + 1) ≤
      ((distinctSumsOfCard A s).card : ℤ) := fixed_cardinality_bound hp A s

/-- The global natural-number version puts `+1` before truncated subtraction. -/
theorem fixed_cardinality_bound_nat {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (s : ℕ) :
    min p (s * A.card + 1 - s ^ 2) ≤ (distinctSumsOfCard A s).card := by
  have h := fixed_cardinality_bound hp A s
  have hmul : ((s * A.card : ℕ) : ℤ) = (s : ℤ) * A.card := Nat.cast_mul _ _
  have hpow : ((s ^ 2 : ℕ) : ℤ) = (s : ℤ) ^ 2 := Nat.cast_pow _ _
  omega

/-- Saturation follows from Theorem 4.6 and the cardinality of the prime field. -/
theorem saturated_eq_univ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (s : ℕ)
    (hs : (p : ℤ) ≤ (s : ℤ) * A.card - (s : ℤ) ^ 2 + 1) :
    distinctSumsOfCard A s = Finset.univ := by
  classical
  have h := fixed_cardinality_bound (Fact.out : p.Prime) A s
  rw [min_eq_left hs] at h
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ, ZMod.card]
  exact_mod_cast h

end MathPapers.Combinatorics.AlonFixed
