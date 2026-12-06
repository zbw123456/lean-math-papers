import MathPapers.Combinatorics.DistinctSums

/-!
# Alon's Theorem 4.3: the binary Erdős–Heilbronn bound

Author manuscript p. 6. We supply the reduction from the local Proposition 4.2:
erase one representative in the small case, and shrink to the critical size in
the saturated case. No external sumset lower bound is used.
-/

open scoped BigOperators
open MathPapers.Combinatorics.AlonDistinct

namespace MathPapers.Combinatorics.AlonErdosHeilbronn

/-- Sums `a + b` with `a ∈ A`, `b ∈ B`, and `a ≠ b`. -/
noncomputable def restrictedPairSums {R : Type*} [AddCommMonoid R] (A B : Finset R) :
    Finset R := distinctSums ![A, B]

theorem mem_restrictedPairSums {R : Type*} [AddCommMonoid R] (A B : Finset R) (z : R) :
    z ∈ restrictedPairSums A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + b = z := by
  rw [restrictedPairSums, mem_distinctSums]
  constructor
  · rintro ⟨v, hv, hi, hz⟩
    refine ⟨v 0, hv 0, v 1, hv 1, ?_, ?_⟩
    · exact fun he => (by decide : (0 : Fin 2) ≠ 1) (hi he)
    · simpa only [Fin.sum_univ_two] using hz
  · rintro ⟨a, ha, b, hb, hab, hz⟩
    refine ⟨![a, b], ?_, ?_, ?_⟩
    · simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro ha hb
    · simp [Function.Injective, Fin.forall_fin_two, hab, hab.symm]
    · simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hz

theorem restrictedPairSums_mono {R : Type*} [AddCommMonoid R]
    {A B C D : Finset R} (hAC : A ⊆ C) (hBD : B ⊆ D) :
    restrictedPairSums A B ⊆ restrictedPairSums C D := by
  intro z hz
  obtain ⟨a, ha, b, hb, hab, hz⟩ := (mem_restrictedPairSums A B z).mp hz
  exact (mem_restrictedPairSums C D z).mpr ⟨a, hAC ha, b, hBD hb, hab, hz⟩

/-- Erasing one point from the second copy loses no sum: swap the two coordinates if needed. -/
theorem restrictedPairSums_erase_right {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (A : Finset R) (x : R) : restrictedPairSums A (A.erase x) = restrictedPairSums A A := by
  apply Finset.Subset.antisymm
  · exact restrictedPairSums_mono (Finset.Subset.refl A) (Finset.erase_subset x A)
  · intro z hz
    obtain ⟨a, ha, b, hb, hab, hz⟩ := (mem_restrictedPairSums A A z).mp hz
    apply (mem_restrictedPairSums A (A.erase x) z).mpr
    by_cases hbx : b = x
    · refine ⟨b, hb, a, Finset.mem_erase.mpr ⟨?_, ha⟩, hab.symm, ?_⟩
      · simpa only [← hbx] using hab
      · simpa only [add_comm] using hz
    · exact ⟨a, ha, b, Finset.mem_erase.mpr ⟨hbx, hb⟩, hab, hz⟩

/-- Empty and singleton sets have no pair of distinct representatives. -/
theorem restrictedPairSums_self_of_card_le_one {R : Type*} [AddCommMonoid R]
    (A : Finset R) (hA : A.card ≤ 1) : restrictedPairSums A A = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨a, ha, b, hb, hab, _⟩ := (mem_restrictedPairSums A A z).mp hz
  exact hab (Finset.card_le_one.mp hA a ha b hb)

/-- The two-element boundary is sharp in every commutative additive monoid. -/
theorem restrictedPairSums_pair {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (a b : R) (hab : a ≠ b) : restrictedPairSums {a, b} {a, b} = {a + b} := by
  ext z
  rw [mem_restrictedPairSums, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hz.symm
    · simpa only [add_comm] using hz.symm
    · exact (hxy rfl).elim
  · rintro rfl
    exact ⟨a, by simp, b, by simp, hab, rfl⟩

/-- The two-set specialization of the already proved Proposition 4.2. -/
theorem two_set_bound {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) (hne : A.card ≠ B.card)
    (hsize : A.card + B.card ≤ p + 2) :
    A.card + B.card - 2 ≤ (restrictedPairSums A B).card := by
  have hnonempty : ∀ i : Fin 2, (![A, B] i).Nonempty := by
    simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro hA hB
  have hinj : Function.Injective (fun i : Fin 2 => (![A, B] i).card) := by
    simp [Function.Injective, Fin.forall_fin_two, hne, hne.symm]
  have hsum : ∑ i : Fin 2, (![A, B] i).card ≤ p + (2 + 1).choose 2 - 1 := by
    have hp0 := hp.pos
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    omega
  have h := proposition_4_2 hp ![A, B] hnonempty hinj hsum
  have ha := Finset.card_pos.mpr hA
  have hb := Finset.card_pos.mpr hB
  change _ ≤ (restrictedPairSums A B).card at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h
  omega

/-- Alon's consequence of Proposition 4.2 at or below the critical cardinality. -/
theorem bound_of_small_card {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : 2 ≤ A.card) (hsize : 2 * A.card ≤ p + 3) :
    2 * A.card - 3 ≤ (restrictedPairSums A A).card := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have he : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
  have h := two_set_bound hp A (A.erase x) ⟨x, hx⟩
    (Finset.card_pos.mp (by rw [he]; omega)) (by rw [he]; omega) (by rw [he]; omega)
  rw [restrictedPairSums_erase_right, he] at h
  omega

/-- Saturation admits a subset of the critical size `(p + 3) / 2`.
The prime two cannot satisfy the saturation hypothesis. -/
theorem exists_saturating_subset {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hsize : p ≤ 2 * A.card - 3) :
    ∃ B ⊆ A, B.card = (p + 3) / 2 ∧ 2 ≤ B.card ∧ 2 * B.card = p + 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcard : A.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ A
  have hp2 := hp.two_le
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · omega
    · exact ho
  have hk : (p + 3) / 2 ≤ A.card := by omega
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hk
  refine ⟨B, hBA, hB, ?_, ?_⟩ <;> omega

/-- In the saturated range every residue is a sum of two distinct elements of `A`. -/
theorem saturated_eq_univ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hsize : p ≤ 2 * A.card - 3) : restrictedPairSums A A = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨B, hBA, _hBcard, hBtwo, hBsize⟩ := exists_saturating_subset hp A hsize
  have hB := bound_of_small_card hp B hBtwo (by omega)
  have hmono := Finset.card_le_card (restrictedPairSums_mono hBA hBA)
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ, ZMod.card]
  omega

/-- Natural-number form of Theorem 4.3, also valid for the empty set. -/
theorem erdos_heilbronn {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) :
    min p (2 * A.card - 3) ≤ (restrictedPairSums A A).card := by
  classical
  by_cases hsmall : A.card ≤ 1
  · rw [restrictedPairSums_self_of_card_le_one A hsmall]
    have hz : 2 * A.card - 3 = 0 := by omega
    simp [hz]
  · by_cases hsize : 2 * A.card ≤ p + 3
    · exact (Nat.min_le_right _ _).trans (bound_of_small_card hp A (by omega) hsize)
    · letI : Fact p.Prime := ⟨hp⟩
      rw [saturated_eq_univ A (by omega), Finset.card_univ, ZMod.card]
      exact Nat.min_le_left _ _

/-- Alon (1999), Theorem 4.3, with integer subtraction exactly as in the paper.
The nonempty hypothesis is retained; the singleton case has right-hand side `-1`. -/
theorem theorem_4_3 {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : A.Nonempty) :
    min (p : ℤ) (2 * (A.card : ℤ) - 3) ≤ ((restrictedPairSums A A).card : ℤ) := by
  have h := erdos_heilbronn hp A
  have hpos := Finset.card_pos.mpr hA
  omega

end MathPapers.Combinatorics.AlonErdosHeilbronn
