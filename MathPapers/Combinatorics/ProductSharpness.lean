import MathPapers.Combinatorics.ProductRestrictedSums

/-! # Sharpness of Alon's product-restricted sum bound

Alon–Nathanson–Ruzsa (1995), published Theorem 4, p. 254.
The endpoint progression degenerates at total size `p + 2`. There we use
a reflected complement through a pair of distinct inverses when `p ≥ 5`.
-/

open MathPapers.Combinatorics.AlonProduct

namespace MathPapers.Combinatorics.AlonProductSharp

/-- The first `n` terms of the progression with initial term `a` and difference `d`. -/
def progression {p : ℕ} (a d : ZMod p) (n : ℕ) : Finset (ZMod p) :=
  (Finset.range n).image (fun i : ℕ => a + i * d)

theorem card_progression {p n : ℕ} [Fact p.Prime] (a d : ZMod p) (hd : d ≠ 0)
    (hn : n ≤ p) : (progression a d n).card = n := by
  unfold progression
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hij := mul_right_cancel₀ hd (add_left_cancel h)
  have hi' := (Finset.mem_range.mp hi).trans_le hn
  have hj' := (Finset.mem_range.mp hj).trans_le hn
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val hij

theorem cast_ne_zero {p n : ℕ} (h : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
  intro hz
  have := (ZMod.natCast_zmod_eq_zero_iff_dvd n p).mp hz
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd h this)

/-- Solve the two endpoint equations for a nonzero common difference. -/
theorem endpoint_step {p u v : ℕ} [Fact p.Prime] (hu : 0 < u) (hv : 0 < v)
    (hs : u + v < p) : ∃ d : ZMod p, d ≠ 0 ∧ (1 + u * d) * (1 + v * d) = 1 := by
  have hx : (u : ZMod p) ≠ 0 := cast_ne_zero hu (by omega)
  have hy : (v : ZMod p) ≠ 0 := cast_ne_zero hv (by omega)
  have hxy : (u : ZMod p) + v ≠ 0 := by
    rw [← Nat.cast_add]
    exact cast_ne_zero (by omega) hs
  let d : ZMod p := -((u : ZMod p) + v) / ((u : ZMod p) * v)
  refine ⟨d, div_ne_zero (neg_ne_zero.mpr hxy) (mul_ne_zero hx hy), ?_⟩
  have he : d * ((u : ZMod p) * v) = -((u : ZMod p) + v) :=
    div_mul_cancel₀ _ (mul_ne_zero hx hy)
  calc
    _ = 1 + d * (((u : ZMod p) + v) + d * (u * v)) := by ring
    _ = 1 := by rw [he]; ring

/-- On the critical line the endpoint equation forces difference zero. -/
theorem endpoint_step_degenerates {p u v : ℕ} [Fact p.Prime] (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = p) (d : ZMod p) (he : (1 + u * d) * (1 + v * d) = 1) : d = 0 := by
  have hx : (u : ZMod p) ≠ 0 := cast_ne_zero hu (by omega)
  have hy : (v : ZMod p) ≠ 0 := cast_ne_zero hv (by omega)
  have hxy : (u : ZMod p) + v = 0 := by rw [← Nat.cast_add, hs, ZMod.natCast_self]
  have h : d * d * ((u : ZMod p) * v) = 0 := by
    calc
      _ = (1 + u * d) * (1 + v * d) - 1 - ((u : ZMod p) + v) * d := by ring
      _ = 0 := by rw [he, hxy]; ring
  by_contra hd
  exact mul_ne_zero (mul_ne_zero hd hd) (mul_ne_zero hx hy) h

theorem progression_subset {p u v : ℕ} [Fact p.Prime] (d : ZMod p)
    (he : (1 + u * d) * (1 + v * d) = 1) :
    productRestrictedSums (progression 1 d (u + 1)) (progression 1 d (v + 1)) ⊆
      (Finset.Ioo 0 (u + v)).image (fun t : ℕ => (2 : ZMod p) + t * d) := by
  intro z hz
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_productRestrictedSums _ _ _).mp hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  refine Finset.mem_image.mpr ⟨i + j, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, by push_cast; ring⟩
  · by_contra! h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hab (by simp)
  · by_contra! h
    obtain ⟨rfl, rfl⟩ : i = u ∧ j = v := by omega
    exact hab he

/-- The restricted sums fill the progression with its two endpoint indices removed. -/
theorem progression_exact {p u v : ℕ} [Fact p.Prime] (hu : 0 < u) (hv : 0 < v)
    (hs : u + v < p) (d : ZMod p) (hd : d ≠ 0) (he : (1 + u * d) * (1 + v * d) = 1) :
    let A := progression 1 d (u + 1)
    let B := progression 1 d (v + 1)
    productRestrictedSums A B = (Finset.Ioo 0 (u + v)).image (fun t : ℕ => (2 : ZMod p) + t * d) ∧
      (productRestrictedSums A B).card = u + v - 1 := by
  dsimp only
  have hA := card_progression (1 : ZMod p) d hd (show u + 1 ≤ p by omega)
  have hB := card_progression (1 : ZMod p) d hd (show v + 1 ≤ p by omega)
  have hlo := proposition_4_7 (Fact.out : p.Prime) _ _
    (Finset.card_pos.mp (show 0 < (progression 1 d (u + 1)).card by omega))
    (Finset.card_pos.mp (show 0 < (progression 1 d (v + 1)).card by omega))
  rw [hA, hB] at hlo
  have hsub := progression_subset d he
  have hcard := Finset.card_le_card hsub
  have hub := Finset.card_image_le (s := Finset.Ioo 0 (u + v)) (f := fun t : ℕ => (2 : ZMod p) + t * d)
  rw [Nat.card_Ioo] at hub
  exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega⟩

/-- Reflect the complement of `A`, adding back the two inverse points. -/
def reflectedRight {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (r s : ZMod p) : Finset (ZMod p) :=
  (insert r (insert s Aᶜ)).image (fun t => r + s - t)

theorem card_reflectedRight {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {r s : ZMod p}
    (hr : r ∈ A) (hs : s ∈ A) (hne : r ≠ s) :
    (reflectedRight A r s).card = p - A.card + 2 := by
  classical
  rw [reflectedRight, Finset.card_image_of_injective _ sub_right_injective]
  simp [hne, hr, hs, Finset.card_compl, ZMod.card]

theorem missing_inverse_sum {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {r s : ZMod p}
    (hrs : r * s = 1) : r + s ∉ productRestrictedSums A (reflectedRight A r s) := by
  intro hz
  obtain ⟨a, ha, b, hb, hab, he⟩ := (mem_productRestrictedSums _ _ _).mp hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  have hat : a = t := by linear_combination he
  subst t
  simp only [Finset.mem_insert, Finset.mem_compl] at ht
  rcases ht with rfl | rfl | hout
  · exact hab (by simpa using hrs)
  · exact hab (by simpa [mul_comm] using hrs)
  · exact hout ha

/-- The residues 2 and 1/2 form a distinct inverse pair for every prime at least 5. -/
theorem two_inverse_pair {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (2 : ZMod p) * 2⁻¹ = 1 ∧ (2 : ZMod p) ≠ 2⁻¹ := by
  have h2 : (2 : ZMod p) ≠ 0 := cast_ne_zero (n := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := cast_ne_zero (n := 3) (by decide) (by omega)
  refine ⟨mul_inv_cancel₀ h2, fun he => h3 ?_⟩
  have h : (2 : ZMod p) * 2 = 1 := (congrArg (fun x : ZMod p => 2 * x) he).trans (mul_inv_cancel₀ h2)
  linear_combination h

/-- With total size `p+2` precisely one sum is missing from this explicit pair. -/
theorem critical_pair {p k l : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hk : 2 ≤ k) (hkp : k ≤ p) (hsum : k + l = p + 2) :
    let r := (2 : ZMod p)
    let s := r⁻¹
    let A := progression r (s - r) k
    let B := reflectedRight A r s
    A.card = k ∧ B.card = l ∧ productRestrictedSums A B = Finset.univ.erase (r + s) := by
  classical
  let r : ZMod p := 2
  let s := r⁻¹
  let A := progression r (s - r) k
  change A.card = k ∧ (reflectedRight A r s).card = l ∧
    productRestrictedSums A (reflectedRight A r s) = Finset.univ.erase (r + s)
  obtain ⟨hinv, hne⟩ := two_inverse_pair hp
  have hA : A.card = k := card_progression r _ (sub_ne_zero.mpr hne.symm) hkp
  have hr : r ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hs : s ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have hB := card_reflectedRight A hr hs hne
  rw [hA] at hB
  have hc : (reflectedRight A r s).card = l := by omega
  have hl := proposition_4_7 (Fact.out : p.Prime) A (reflectedRight A r s) ⟨r, hr⟩
    (Finset.card_pos.mp (show 0 < (reflectedRight A r s).card by omega))
  rw [hA, hc] at hl
  refine ⟨hA, hc, Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩) ?_⟩
  · rintro rfl
    exact missing_inverse_sum A hinv hz
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega

theorem critical_two_all_sums :
    ∀ A B : Finset (ZMod 2), A.card + B.card = 4 → ∀ z : ZMod 2,
      ∃ a ∈ A, ∃ b ∈ B, a * b ≠ 1 ∧ a + b = z := by decide

theorem critical_three_all_sums :
    ∀ A B : Finset (ZMod 3), A.card + B.card = 5 → ∀ z : ZMod 3,
      ∃ a ∈ A, ∃ b ∈ B, a * b ≠ 1 ∧ a + b = z := by decide

/-- Exhaustively check the two small prime fields at the critical total size. -/
theorem small_prime_critical {p : ℕ} [Fact p.Prime] (hsmall : p < 5) (A B : Finset (ZMod p))
    (hsum : A.card + B.card = p + 2) : productRestrictedSums A B = Finset.univ := by
  have hp : p.Prime := Fact.out
  have hcases : p = 2 ∨ p = 3 := by
    have h := hp.two_le
    have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    omega
  apply Finset.eq_univ_of_forall
  intro z
  apply (mem_productRestrictedSums _ _ _).mpr
  rcases hcases with rfl | rfl
  · exact critical_two_all_sums A B hsum z
  · exact critical_three_all_sums A B hsum z

/-- A singleton side has sharp minimum one less than the other size, including size one. -/
theorem singleton_minimum {p l : ℕ} [Fact p.Prime] (hl : 0 < l) (hlp : l ≤ p) :
    (∀ A B : Finset (ZMod p), A.card = 1 → B.card = l → l - 1 ≤ (productRestrictedSums A B).card) ∧
      ∃ B : Finset (ZMod p), B.card = l ∧ (productRestrictedSums {1} B).card = l - 1 := by
  classical
  constructor
  · intro A B hA hB
    rw [← hB]
    exact right_card_sub_one_le A B (Finset.card_pos.mp (by omega))
  · let B := progression (1 : ZMod p) 1 l
    have hc := card_progression (1 : ZMod p) 1 one_ne_zero hlp
    have h1 : 1 ∈ B := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hl, by simp⟩
    refine ⟨B, hc, ?_⟩
    have he : productRestrictedSums {1} B = (B.erase 1).image (fun b => 1 + b) := by
      ext z
      simp only [mem_productRestrictedSums, Finset.mem_singleton, exists_eq_left, one_mul,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨b, hb, hn, rfl⟩
        exact ⟨b, ⟨hn, hb⟩, rfl⟩
      · rintro ⟨b, ⟨hn, hb⟩, rfl⟩
        exact ⟨b, hb, hn, rfl⟩
    rw [he, Finset.card_image_of_injective _ (add_right_injective _), Finset.card_erase_of_mem h1]
    exact congrArg (fun n => n - 1) hc

theorem singleton_minimum_right {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k ≤ p) :
    (∀ A B : Finset (ZMod p), A.card = k → B.card = 1 → k - 1 ≤ (productRestrictedSums A B).card) ∧
      ∃ A : Finset (ZMod p), A.card = k ∧ (productRestrictedSums A {1}).card = k - 1 := by
  obtain ⟨hbound, A, hA, hcard⟩ := singleton_minimum hk hkp
  constructor
  · intro C D hC hD
    rw [productRestrictedSums_comm]
    exact hbound D C hD hC
  · exact ⟨A, hA, (congrArg Finset.card (productRestrictedSums_comm A {1})).trans hcard⟩

theorem exists_extremal_pair {p k l : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hkp : k ≤ p) (hlp : l ≤ p)
    (hcrit : k + l ≠ p + 2 ∨ 5 ≤ p) :
    ∃ A B : Finset (ZMod p), A.card = k ∧ B.card = l ∧
      ((productRestrictedSums A B).card : ℤ) = min (p : ℤ) ((k : ℤ) + l - 3) := by
  by_cases hshort : k + l ≤ p + 1
  · let u := k - 1
    let v := l - 1
    have hu : 0 < u := by dsimp [u]; omega
    have hv : 0 < v := by dsimp [v]; omega
    have hku : u + 1 = k := by dsimp [u]; omega
    have hlv : v + 1 = l := by dsimp [v]; omega
    have hs : u + v < p := by omega
    obtain ⟨d, hd, he⟩ := endpoint_step hu hv hs
    refine ⟨progression 1 d (u + 1), progression 1 d (v + 1), ?_, ?_, ?_⟩
    · exact (card_progression 1 d hd (by omega)).trans hku
    · exact (card_progression 1 d hd (by omega)).trans hlv
    · rw [(progression_exact hu hv hs d hd he).2]
      omega
  by_cases heq : k + l = p + 2
  · have hp : 5 ≤ p := hcrit.resolve_left (not_not_intro heq)
    obtain ⟨hA, hB, he⟩ := critical_pair hp hk hkp heq
    refine ⟨_, _, hA, hB, ?_⟩
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  · let A := progression (0 : ZMod p) 1 k
    let B := progression (0 : ZMod p) 1 l
    have hA : A.card = k := card_progression 0 1 one_ne_zero hkp
    have hB : B.card = l := card_progression 0 1 one_ne_zero hlp
    refine ⟨A, B, hA, hB, ?_⟩
    rw [saturated_eq_univ A B (by omega), Finset.card_univ, ZMod.card]
    omega

/-- Exact range of attainment of the original integer lower bound among all
nonempty sizes. The critical small - prime exceptions consist of three ordered triples. -/
theorem proposition_4_7_sharp_iff {p k l : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hl : 0 < l) (hkp : k ≤ p) (hlp : l ≤ p) :
    (∃ A B : Finset (ZMod p), A.card = k ∧ B.card = l ∧
      ((productRestrictedSums A B).card : ℤ) = min (p : ℤ) ((k : ℤ) + l - 3)) ↔
      2 ≤ k ∧ 2 ≤ l ∧ (k + l ≠ p + 2 ∨ 5 ≤ p) := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hk' : 2 ≤ k := by
      by_contra! hh
      have h := (singleton_minimum hl hlp).1 A B (by omega) hB
      omega
    have hl' : 2 ≤ l := by
      by_contra! hh
      have h := (singleton_minimum_right hk hkp).1 A B hA (by omega)
      omega
    refine ⟨hk', hl', ?_⟩
    by_contra! hf
    have he := small_prime_critical hf.2 A B (by omega)
    rw [he, Finset.card_univ, ZMod.card] at hcard
    omega
  · rintro ⟨hk', hl', hcrit⟩
    exact exists_extremal_pair hk' hl' hkp hlp hcrit

end MathPapers.Combinatorics.AlonProductSharp
