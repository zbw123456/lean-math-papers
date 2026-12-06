import MathPapers.Combinatorics.PrimeZeroSum
import Mathlib.Data.Nat.Factorization.Induction

/-! # The one-dimensional Erdős–Ginzburg–Ziv threshold

Alon, Section 8, author manuscript p. 17. The prime case is Proposition 8.2.
Divide each block sum by the first factor before applying the second factor's
induction hypothesis. Distinct positions may carry equal values.
-/

open Finset

namespace MathPapers.Combinatorics.AlonCompositeZeroSum

variable {I : Type*}

/-- Every length-m integer sequence has exactly n positions with integral mean. -/
def SequenceLength (n m : ℕ) : Prop :=
  ∀ x : Fin m → ℤ, ∃ T : Finset (Fin m), T.card = n ∧ (n : ℤ) ∣ ∑ i ∈ T, x i

/-- The paper's lattice-point formulation, in dimension one. -/
def LatticeLength (n m : ℕ) : Prop :=
  ∀ U : Finset ℤ, U.card = m → ∃ T ⊆ U, T.card = n ∧ (n : ℤ) ∣ ∑ x ∈ T, x

theorem prime_sequence (p : ℕ) (hp : p.Prime) : SequenceLength p (2*p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro x
  obtain ⟨T,hT,hs⟩ := AlonZeroSum.proposition_8_2 (fun i => (x i : ZMod p))
  exact ⟨T,hT,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hs)⟩

/-- Apply a fixed-length theorem to any sufficiently large pool of positions. -/
theorem select_in_pool {n m : ℕ} (h : SequenceLength n m) (U : Finset I)
    (hU : m ≤ U.card) (x : I → ℤ) :
    ∃ T ⊆ U, T.card = n ∧ (n : ℤ) ∣ ∑ i ∈ T, x i := by
  classical
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hU
  let e := (equivFinOfCardEq hw).symm
  let f : Fin m ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨T,ht,hs⟩ := h (fun i => x (f i))
  refine ⟨T.map f,?_,by simpa using ht,by simpa using hs⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact hW (e j).property

/-- Repeatedly extract disjoint blocks, keeping a reserve of a−1 unused positions. -/
theorem disjoint_blocks {a : ℕ} (ha : 0 < a) (h : SequenceLength a (2*a-1))
    (x : I → ℤ) (k : ℕ) (U : Finset I) (hU : a*k + (a-1) ≤ U.card) :
    ∃ B : Finset (Finset I), B.card = k ∧ (B : Set (Finset I)).PairwiseDisjoint id ∧
      ∀ T ∈ B, T ⊆ U ∧ T.card = a ∧ (a : ℤ) ∣ ∑ i ∈ T, x i := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hU
    obtain ⟨T,ht,hcard,hd⟩ := select_in_pool h U (by omega) x
    have hrest : a*k + (a-1) ≤ (U \ T).card := by
      rw [card_sdiff ht,hcard]
      omega
    obtain ⟨B,hB,hdis,hmem⟩ := ih (U \ T) hrest
    have hpair (W : Finset I) (hw : W ∈ B) : Disjoint T W :=
      disjoint_sdiff_self_right.mono_right (hmem W hw).1
    have hn : T ∉ B := fun hh => (show T.Nonempty from card_pos.mp (hcard ▸ ha)).ne_empty
      (disjoint_self.mp (hpair T hh))
    refine ⟨insert T B,by simp [hn,hB],?_,?_⟩
    · rw [coe_insert]
      exact hdis.insert (fun W hw _ => hpair W hw)
    · intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨ht,hcard,hd⟩
      · exact ⟨(hmem W hw).1.trans sdiff_subset,(hmem W hw).2⟩

/-- EGZ is multiplicative in the modulus, including repeated prime factors. -/
theorem mul_sequence {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha' : SequenceLength a (2*a-1)) (hb' : SequenceLength b (2*b-1)) :
    SequenceLength (a*b) (2*(a*b)-1) := by
  classical
  intro x
  have size : a*(2*b-1)+(a-1) ≤ (univ : Finset (Fin (2*(a*b)-1))).card := by
    rw [card_univ,Fintype.card_fin]
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have k : 2*(c+1)-1 = 2*c+1 := by omega
    rw [k]
    simp only [Nat.mul_add,Nat.mul_one]
    nlinarith [Nat.sub_add_cancel ha, Nat.sub_add_cancel (show 1 ≤ 2*(a*(c+1)) by nlinarith)]
  obtain ⟨B,hB,hdis,hmem⟩ := disjoint_blocks ha ha' x (2*b-1) univ size
  let q (T : Finset _) := (∑ i ∈ T, x i) / (a : ℤ)
  obtain ⟨C,hCB,hC,hs⟩ := select_in_pool hb' B hB.ge q
  have hd : (C : Set _).PairwiseDisjoint id := hdis.subset hCB
  have factor (T : Finset _) (ht : T ∈ C) : (∑ i ∈ T, x i) = a * q T :=
    (Int.mul_ediv_cancel' (hmem T (hCB ht)).2.2).symm
  refine ⟨C.biUnion id,?_,?_⟩
  · rw [card_biUnion hd]
    simp only [id_eq]
    rw [sum_congr rfl (fun T hT => (hmem T (hCB hT)).2.1)]
    simp [hC,Nat.mul_comm]
  · obtain ⟨z,hz⟩ := hs
    refine ⟨z,?_⟩
    rw [sum_biUnion hd]
    simp only [id_eq]
    rw [sum_congr rfl factor,← mul_sum,hz,Nat.cast_mul,mul_assoc]

theorem all_moduli (n : ℕ) (hn : 0 < n) : SequenceLength n (2*n-1) := by
  apply Nat.prime_composite_induction (P := fun n => 0 < n → SequenceLength n (2*n-1)) _ _ _ _ n hn
  · omega
  · intro _ x
    exact ⟨univ,by simp,one_dvd _⟩
  · exact fun p hp _ => prime_sequence p hp
  · intro a ha hA b hb hB _
    exact mul_sequence (by omega) (by omega) (hA (by omega)) (hB (by omega))

/-- The usual residue-sequence statement for every positive modulus. -/
theorem cyclic_zero_sum {n : ℕ} (hn : 0 < n) (x : Fin (2*n-1) → ZMod n) :
    ∃ T : Finset (Fin (2*n-1)), T.card = n ∧ ∑ i ∈ T, x i = 0 := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨T,hT,hs⟩ := all_moduli n hn (fun i => ((x i).val : ℤ))
  refine ⟨T,hT,?_⟩
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs


/-- A sequence bound applies in particular to distinct lattice points. -/
theorem sequence_to_lattice {n m : ℕ} (h : SequenceLength n m) : LatticeLength n m := by
  intro U hU
  exact select_in_pool h U hU.ge id

/-- Distinct negative multiples of n and positive integers congruent to 1.
There are n−1 of each, even though only two residue classes are used. -/
def witnessLabel (n : ℕ) : Fin (n-1) ⊕ Fin (n-1) → ℤ :=
  Sum.elim (fun i => (n : ℤ) * (-(i.val+1))) (fun i => (n : ℤ)*i.val + 1)

theorem witnessLabel_injective {n : ℕ} (hn : 0 < n) : Function.Injective (witnessLabel n) := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have left (i : Fin (n-1)) : witnessLabel n (.inl i) < 0 :=
    mul_neg_of_pos_of_neg hn' (by omega)
  have right (i : Fin (n-1)) : 0 < witnessLabel n (.inr i) := by
    change 0 < (n : ℤ)*i.val + 1
    positivity
  rintro (i|i) (j|j) h
  · apply congrArg Sum.inl
    apply Fin.ext
    have he := mul_left_cancel₀ hn'.ne' (show (n : ℤ)*(-(i.val+1)) = n*(-(j.val+1)) from h)
    omega
  · exact False.elim ((lt_trans (left i) (right j)).ne h)
  · exact False.elim ((lt_trans (left j) (right i)).ne h.symm)
  · apply congrArg Sum.inr
    apply Fin.ext
    have he := mul_left_cancel₀ hn'.ne' (add_right_cancel
      (show (n : ℤ)*i.val+1 = n*j.val+1 from h))
    exact_mod_cast he

theorem no_divisible_witness {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin (n-1) ⊕ Fin (n-1))) (hs : S.card = n) :
    ¬ (n : ℤ) ∣ ∑ i ∈ S, witnessLabel n i := by
  have split := card_toLeft_add_card_toRight (u := S)
  have hleft := card_le_univ S.toLeft
  have hright := card_le_univ S.toRight
  simp only [Fintype.card_fin] at hleft hright
  have h0 : 0 < S.toRight.card := by omega
  have hlt : S.toRight.card < n := by omega
  have hsum : (∑ i ∈ S, witnessLabel n i) =
      (n : ℤ) * ((∑ i ∈ S.toLeft, -((i.val : ℤ)+1)) + ∑ i ∈ S.toRight, (i.val : ℤ)) +
      S.toRight.card := by
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [witnessLabel,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,mul_one,mul_add]
    ring
  rw [hsum, dvd_add_right (dvd_mul_right _ _), Int.natCast_dvd_natCast]
  exact fun hd => (Nat.not_le.mpr hlt) (Nat.le_of_dvd h0 hd)

/-- A genuine set of 2n−2 distinct lattice points realizing the lower bound. -/
theorem zero_one_obstruction (n : ℕ) (hn : 0 < n) :
    ∃ U : Finset ℤ, U.card = 2*(n-1) ∧
      ∀ T ⊆ U, T.card = n → ¬ (n : ℤ) ∣ ∑ x ∈ T, x := by
  classical
  let f := witnessLabel n
  have hi := witnessLabel_injective hn
  refine ⟨univ.image f,?_,?_⟩
  · simp [f,card_image_of_injective _ hi,two_mul]
  · intro T ht hc
    obtain ⟨S,_,rfl⟩ := subset_image_iff.mp ht
    rw [card_image_of_injective _ hi] at hc
    rw [sum_image fun x _ y _ h => hi h]
    exact no_divisible_witness hn S hc

theorem lattice_lower {n m : ℕ} (hn : 0 < n) (h : LatticeLength n m) : 2*n-1 ≤ m := by
  by_contra! hlt
  obtain ⟨U,hU,hno⟩ := zero_one_obstruction n hn
  have hm : m ≤ U.card := by omega
  obtain ⟨W,hw,hcard⟩ := exists_subset_card_eq hm
  obtain ⟨T,ht,hT,hd⟩ := h W hcard
  exact hno T (ht.trans hw) hT hd

/-- Alon Section 8, f(n,1)=2n−1. This is the least length for sets of lattice points. -/
theorem lattice_threshold (n : ℕ) (hn : 0 < n) :
    IsLeast {m | LatticeLength n m} (2*n-1) :=
  ⟨sequence_to_lattice (all_moduli n hn), fun _ h => lattice_lower hn h⟩

/-- A rational centroid is a lattice point exactly when its numerator is divisible by n. -/
theorem integral_centroid_iff {n : ℕ} (hn : 0 < n) (z : ℤ) :
    (∃ c : ℤ, (z : ℚ) / (n : ℚ) = c) ↔ (n : ℤ) ∣ z := by
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have h := (div_eq_iff hne).mp hc
    rw [mul_comm] at h
    exact_mod_cast h
  · rintro ⟨c,rfl⟩
    refine ⟨c,(div_eq_iff hne).mpr ?_⟩
    push_cast
    ring

/-- The minimum in the paper's definition, explicitly using the rational centroid. -/
noncomputable def fOne (n : ℕ) : ℕ :=
  sInf {m | ∀ U : Finset ℤ, U.card = m →
    ∃ T ⊆ U, T.card = n ∧ ∃ c : ℤ, ((∑ x ∈ T, x : ℤ) : ℚ) / (n : ℚ) = c}

theorem f_one (n : ℕ) (hn : 0 < n) : fOne n = 2*n-1 := by
  simpa only [fOne,integral_centroid_iff hn,LatticeLength] using (lattice_threshold n hn).csInf_eq

/-- The same sharp threshold for sequences permitting repeated integers. -/
theorem sequence_threshold (n : ℕ) (hn : 0 < n) :
    IsLeast {m | SequenceLength n m} (2*n-1) :=
  ⟨all_moduli n hn, fun _ h => lattice_lower hn (sequence_to_lattice h)⟩

example : IsLeast {m | LatticeLength 1 m} 1 := lattice_threshold 1 (by decide)

example : IsLeast {m | SequenceLength 4 m} 7 := sequence_threshold 4 (by decide)

end MathPapers.Combinatorics.AlonCompositeZeroSum
