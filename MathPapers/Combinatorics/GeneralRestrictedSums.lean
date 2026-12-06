import MathPapers.Combinatorics.DistinctSums

/-!
# Alon's Theorem 4.5: general families

The greedy cardinalities in equation (7) are reduced, one unit at a time,
to the ceiling of the local Proposition 4.2. No sumset bound is imported.
-/

open scoped BigOperators
open MathPapers.Combinatorics.AlonDistinct

namespace MathPapers.Combinatorics.AlonGeneral

/-- Equation (7), with natural subtraction. Positivity of the last term will
ensure that no subtraction in the relevant recurrence is truncated. -/
def greedySizes {k : ℕ} (b : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  Fin.induction (b 0) (fun j previous => min (previous - 1) (b j.succ)) i

theorem greedySizes_zero {k : ℕ} (b : Fin (k + 1) → ℕ) : greedySizes b 0 = b 0 := rfl

theorem greedySizes_succ {k : ℕ} (b : Fin (k + 1) → ℕ) (i : Fin k) :
    greedySizes b i.succ = min (greedySizes b i.castSucc - 1) (b i.succ) := by
  simp [greedySizes]

theorem greedySizes_le {k : ℕ} (b : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    greedySizes b i ≤ b i := by
  refine Fin.cases (by rw [greedySizes_zero]) (fun j => ?_) i
  rw [greedySizes_succ]
  exact Nat.min_le_right _ _

theorem greedySizes_antitone {k : ℕ} (b : Fin (k + 1) → ℕ) :
    Antitone (greedySizes b) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  rw [greedySizes_succ]
  exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _)

theorem greedySizes_pos {k : ℕ} (b : Fin (k + 1) → ℕ)
    (hlast : 0 < greedySizes b (Fin.last k)) (i : Fin (k + 1)) :
    0 < greedySizes b i :=
  hlast.trans_le (greedySizes_antitone b (Fin.le_last i))

theorem greedySizes_strictAnti {k : ℕ} (b : Fin (k + 1) → ℕ)
    (hlast : 0 < greedySizes b (Fin.last k)) : StrictAnti (greedySizes b) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  have hpos := greedySizes_pos b hlast i.castSucc
  rw [greedySizes_succ]
  exact (Nat.min_le_left _ _).trans_lt (by omega)

/-- The greedy profile dominates every positive strictly decreasing profile
that fits beneath the input sizes. No ordering assumption on the input is needed. -/
theorem le_greedySizes {k : ℕ} (b d : Fin (k + 1) → ℕ)
    (hd : StrictAnti d) (hle : ∀ i, d i ≤ b i) (i : Fin (k + 1)) :
    d i ≤ greedySizes b i := by
  refine Fin.induction (hle 0) (fun j ih => ?_) i
  rw [greedySizes_succ]
  have hj := hd (Fin.castSucc_lt_succ j)
  exact le_min (by omega) (hle j.succ)

/-- The last-term condition is exactly feasibility of a positive decreasing
size profile, not a necessary condition for an injective selection of elements. -/
theorem greedySizes_last_pos_iff {k : ℕ} (b : Fin (k + 1) → ℕ) :
    0 < greedySizes b (Fin.last k) ↔
      ∃ d : Fin (k + 1) → ℕ, StrictAnti d ∧ (∀ i, 0 < d i) ∧ ∀ i, d i ≤ b i := by
  constructor
  · intro h
    exact ⟨greedySizes b, greedySizes_strictAnti b h, greedySizes_pos b h, greedySizes_le b⟩
  · rintro ⟨d, hd, hp, hle⟩
    exact (hp (Fin.last k)).trans_le (le_greedySizes b d hd hle (Fin.last k))

/-- A positive decreasing profile contains the staircase `n, ..., 1`. -/
theorem staircase_le {n : ℕ} (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (i : Fin n) : n - i.val ≤ d i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.reverseInduction (by simpa using hpos (Fin.last n)) (fun j ih => ?_) i
    have hj := hd (Fin.castSucc_lt_succ j)
    have hv := j.isLt
    change n + 1 - (j.val + 1) ≤ d j.succ at ih
    change n + 1 - j.val ≤ d j.castSucc
    omega

theorem sum_staircase (n : ℕ) : (∑ i : Fin n, (n - i.val)) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    simpa only [Nat.choose_one_right] using (Nat.choose_succ_succ (n + 1) 1).symm

theorem staircase_sum_le {n : ℕ} (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) : (n + 1).choose 2 ≤ ∑ i, d i := by
  rw [← sum_staircase]
  exact Finset.sum_le_sum (fun i _ => staircase_le d hd hpos i)

/-- Lower the last entry above the staircase by one. Later entries are already
on the staircase, so strict decrease and positivity are preserved. -/
theorem exists_decrement {n : ℕ} (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (hsum : (n + 1).choose 2 < ∑ i, d i) :
    ∃ e : Fin n → ℕ, StrictAnti e ∧ (∀ i, 0 < e i) ∧
      (∀ i, e i ≤ d i) ∧ (∑ i, e i) + 1 = ∑ i, d i := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => n - i.val < d i)
  have hS : S.Nonempty := by
    by_contra h
    have hle : ∀ i, d i ≤ n - i.val := by
      intro i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    rw [sum_staircase] at hh
    omega
  let a := S.max' hS
  have ha : n - a.val < d a := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let e := fun i => if i = a then d i - 1 else d i
  have hepos : ∀ i, 0 < e i := by
    intro i
    by_cases hi : i = a
    · subst i
      have hv := a.isLt
      simp only [e, if_pos rfl]
      omega
    · simpa only [e, if_neg hi] using hpos i
  refine ⟨e, ?_, hepos, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = a
    · subst i
      have hj : j ≠ a := ne_of_gt hij
      have hjS : j ∉ S := fun h => (not_le_of_gt hij) (Finset.le_max' S j h)
      have hjle : d j ≤ n - j.val := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hjS
      have hv : a.val < j.val := hij
      have hjv := j.isLt
      simp only [e, if_neg hj, if_pos rfl]
      omega
    · by_cases hj : j = a
      · subst j
        have hh := hd hij
        simp only [e, if_neg hi, if_pos rfl]
        omega
      · simpa only [e, if_neg hi, if_neg hj] using hd hij
  · intro i
    dsimp [e]
    split_ifs <;> omega
  · have hrest : (∑ i ∈ Finset.univ.erase a, e i) = ∑ i ∈ Finset.univ.erase a, d i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact if_neg (Finset.mem_erase.mp hi).1
    have he := Finset.sum_erase_add Finset.univ e (Finset.mem_univ a)
    have hh := Finset.sum_erase_add Finset.univ d (Finset.mem_univ a)
    have hea : e a + 1 = d a := by simp only [e, if_pos rfl]; omega
    omega

/-- Every total between the staircase and the original total is attainable,
without losing positivity, strict decrease or the coordinatewise size bounds. -/
theorem exists_profile_sum {n : ℕ} (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (t : ℕ)
    (hlo : (n + 1).choose 2 ≤ t) (hhi : t ≤ ∑ i, d i) :
    ∃ e : Fin n → ℕ, StrictAnti e ∧ (∀ i, 0 < e i) ∧
      (∀ i, e i ≤ d i) ∧ ∑ i, e i = t := by
  have aux : ∀ r : ℕ, ∀ d : Fin n → ℕ, StrictAnti d → (∀ i, 0 < d i) →
      (∑ i, d i) = t + r →
      ∃ e : Fin n → ℕ, StrictAnti e ∧ (∀ i, 0 < e i) ∧
        (∀ i, e i ≤ d i) ∧ ∑ i, e i = t := by
    intro r
    induction r with
    | zero =>
      intro d hd hpos hsum
      exact ⟨d, hd, hpos, fun _ => le_rfl, by simpa using hsum⟩
    | succ r ih =>
      intro d hd hpos hsum
      obtain ⟨e, he, hep, hed, hes⟩ := exists_decrement d hd hpos (by omega)
      obtain ⟨f, hf, hfp, hfe, hfs⟩ := ih e he hep (by omega)
      exact ⟨f, hf, hfp, fun i => (hfe i).trans (hed i), hfs⟩
  exact aux ((∑ i, d i) - t) d hd hpos (by omega)

theorem distinctSums_mono {R : Type*} [AddCommMonoid R] {n : ℕ}
    {A B : Fin n → Finset R} (hAB : ∀ i, A i ⊆ B i) :
    distinctSums A ⊆ distinctSums B := by
  intro z hz
  obtain ⟨v, hv, hi, hz⟩ := (mem_distinctSums A z).mp hz
  exact (mem_distinctSums B z).mpr ⟨v, fun i => hAB i (hv i), hi, hz⟩

theorem distinctSums_of_empty_coordinate {R : Type*} [AddCommMonoid R] {n : ℕ}
    (A : Fin n → Finset R) (i : Fin n) (hi : A i = ∅) : distinctSums A = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨v, hv, _⟩ := (mem_distinctSums A z).mp hz
  simpa only [hi, Finset.not_mem_empty] using hv i

theorem distinctSums_single_family {R : Type*} [AddCommMonoid R] (A : Finset R) :
    distinctSums (fun _ : Fin 1 => A) = A := by
  classical
  ext z
  rw [mem_distinctSums]
  constructor
  · rintro ⟨v, hv, _, hz⟩
    have he : v 0 = z := by simpa using hz
    simpa only [he] using hv 0
  · intro hz
    exact ⟨fun _ => z, fun _ => hz, fun _ _ _ => Subsingleton.elim _ _, by simp⟩

/-- Select subsets independently, including zero prescribed sizes. -/
theorem exists_subfamily_card {R : Type*} {n : ℕ}
    (A : Fin n → Finset R) (d : Fin n → ℕ) (hle : ∀ i, d i ≤ (A i).card) :
    ∃ B : Fin n → Finset R, (∀ i, B i ⊆ A i) ∧ ∀ i, (B i).card = d i := by
  classical
  choose B hBA hcard using (fun i => Finset.exists_subset_card_eq (hle i))
  exact ⟨B, hBA, hcard⟩

/-- Apply Proposition 4.2 to a selected family whose total is below its ceiling. -/
theorem bound_of_small_profile {p n : ℕ} (hp : p.Prime)
    (A : Fin n → Finset (ZMod p)) (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (hle : ∀ i, d i ≤ (A i).card)
    (hsum : ∑ i, d i ≤ p + (n + 1).choose 2 - 1) :
    (∑ i, d i) - (n + 1).choose 2 + 1 ≤ (distinctSums A).card := by
  obtain ⟨B, hBA, hcard⟩ := exists_subfamily_card A d hle
  have hnonempty : ∀ i, (B i).Nonempty := by
    intro i
    apply Finset.card_pos.mp
    rw [hcard i]
    exact hpos i
  have hinj : Function.Injective (fun i => (B i).card) := by
    intro i j hij
    apply hd.injective
    simpa only [hcard] using hij
  have htotal : (∑ i, (B i).card) = ∑ i, d i := Finset.sum_congr rfl (fun i _ => hcard i)
  have hbound := proposition_4_2 hp B hnonempty hinj (by rw [htotal]; exact hsum)
  rw [htotal] at hbound
  exact hbound.trans (Finset.card_le_card (distinctSums_mono hBA))

/-- In the saturated case, shrink the size profile to total
`p + choose (n+1) 2 - 1`, then apply the already proved small-profile bound. -/
theorem saturated_eq_univ_of_profile {p n : ℕ} [Fact p.Prime]
    (A : Fin n → Finset (ZMod p)) (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (hle : ∀ i, d i ≤ (A i).card)
    (hsum : p ≤ (∑ i, d i) - (n + 1).choose 2 + 1) :
    distinctSums A = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  have hmin := staircase_sum_le d hd hpos
  obtain ⟨e, he, hep, hed, hes⟩ := exists_profile_sum d hd hpos
    (p + (n + 1).choose 2 - 1) (by omega) (by omega)
  have hbound := bound_of_small_profile hp A e he hep
    (fun i => (hed i).trans (hle i)) (by rw [hes])
  rw [hes] at hbound
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ, ZMod.card]
  omega

/-- General-family lower bound from any positive decreasing size profile. -/
theorem bound_of_profile {p n : ℕ} (hp : p.Prime)
    (A : Fin n → Finset (ZMod p)) (d : Fin n → ℕ) (hd : StrictAnti d)
    (hpos : ∀ i, 0 < d i) (hle : ∀ i, d i ≤ (A i).card) :
    min p ((∑ i, d i) - (n + 1).choose 2 + 1) ≤ (distinctSums A).card := by
  by_cases hs : ∑ i, d i ≤ p + (n + 1).choose 2 - 1
  · exact (Nat.min_le_right _ _).trans (bound_of_small_profile hp A d hd hpos hle hs)
  · letI : Fact p.Prime := ⟨hp⟩
    rw [saturated_eq_univ_of_profile A d hd hpos hle (by omega), Finset.card_univ, ZMod.card]
    exact Nat.min_le_left _ _

/-- Theorem 4.5's lower bound, with the greedy recurrence exposed.
It remains valid for an unsorted input family whenever the last greedy size is positive. -/
theorem greedy_sum_bound {p k : ℕ} (hp : p.Prime)
    (A : Fin (k + 1) → Finset (ZMod p))
    (hlast : 0 < greedySizes (fun i => (A i).card) (Fin.last k)) :
    min p ((∑ i, greedySizes (fun j => (A j).card) i) - (k + 2).choose 2 + 1) ≤
      (distinctSums A).card := by
  exact bound_of_profile hp A (greedySizes (fun i => (A i).card))
    (greedySizes_strictAnti _ hlast) (greedySizes_pos _ hlast) (greedySizes_le _)

/-- Positivity automatically rules out more coordinates than field elements. -/
theorem family_length_le_prime {p k : ℕ} (hp : p.Prime)
    (A : Fin (k + 1) → Finset (ZMod p))
    (hlast : 0 < greedySizes (fun i => (A i).card) (Fin.last k)) : k + 1 ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hlo := staircase_le (greedySizes (fun i => (A i).card))
    (greedySizes_strictAnti _ hlast) (greedySizes_pos _ hlast) 0
  have hhi := greedySizes_le (fun i => (A i).card) 0
  have hcard : (A 0).card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ (A 0)
  simp only [Fin.val_zero, Nat.sub_zero] at hlo
  omega

/-- Alon (1999), Theorem 4.5, lower-bound assertion, author manuscript p. 8.
The original ordering and nonempty hypotheses are retained in this interface;
the underlying proof establishes a slightly more general statement. -/
theorem theorem_4_5 {p k : ℕ} (hp : p.Prime)
    (A : Fin (k + 1) → Finset (ZMod p)) (_hA : ∀ i, (A i).Nonempty)
    (_horder : Antitone (fun i => (A i).card))
    (hlast : 0 < greedySizes (fun i => (A i).card) (Fin.last k)) :
    min (p : ℤ) ((∑ i, (greedySizes (fun j => (A j).card) i : ℤ)) -
      ((k + 2).choose 2 : ℤ) + 1) ≤ ((distinctSums A).card : ℤ) := by
  have h := greedy_sum_bound hp A hlast
  have hmin := staircase_sum_le (greedySizes (fun i => (A i).card))
    (greedySizes_strictAnti _ hlast) (greedySizes_pos _ hlast)
  have hcast : (∑ i, (greedySizes (fun j => (A j).card) i : ℤ)) =
      ((∑ i, greedySizes (fun j => (A j).card) i : ℕ) : ℤ) := by simp
  rw [hcast]
  omega

end MathPapers.Combinatorics.AlonGeneral
