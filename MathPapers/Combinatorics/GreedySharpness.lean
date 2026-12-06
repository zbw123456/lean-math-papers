import MathPapers.Combinatorics.GeneralRestrictedSums
import Mathlib.Data.Fin.Tuple.Sort

/-! # Alon 4.5, attainment for every admissible cardinality profile

Use the nested initial intervals in the prime field. Sort the integer lifts of any
selection in descending order to bound its sum before reduction modulo the prime.
-/

open scoped BigOperators
open MathPapers.Combinatorics.AlonDistinct MathPapers.Combinatorics.AlonGeneral

namespace MathPapers.Combinatorics.AlonSharp

/-- The residues of the first `b` nonnegative integers. -/
def initial (p b : ℕ) : Finset (ZMod p) :=
  (Finset.range b).image (fun t : ℕ => (t : ZMod p))

theorem card_initial {p b : ℕ} (hb : b ≤ p) : (initial p b).card = b := by
  unfold initial
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy he
  have hx' := (Finset.mem_range.mp hx).trans_le hb
  have hy' := (Finset.mem_range.mp hy).trans_le hb
  simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
    congrArg ZMod.val he

theorem val_lt_of_mem_initial {p b : ℕ} (hb : b ≤ p) {x : ZMod p} (hx : x ∈ initial p b) :
    x.val < b := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_range.mp ht
  rwa [ZMod.val_natCast_of_lt (h.trans_le hb)]

/-- Descending rearrangement preserves coordinatewise upper bounds when those
bounds are already descending. Count entries at least as large as the i-th entry. -/
theorem sorted_profile {n : ℕ} (b x : Fin n → ℕ) (hb : Antitone b)
    (hx : Function.Injective x) (hfit : ∀ i, x i < b i) :
    ∃ e : Equiv.Perm (Fin n), StrictAnti (fun i => x (e i) + 1) ∧
      ∀ i, x (e i) + 1 ≤ b i := by
  let e := Tuple.sort (fun j => OrderDual.toDual (x j))
  have hanti : Antitone (fun j => x (e j)) :=
    Tuple.monotone_sort (fun j => OrderDual.toDual (x j))
  have hd : StrictAnti (fun i => x (e i) + 1) := by
    intro i j hij
    have hl := hanti hij.le
    have hn : x (e i) ≠ x (e j) := fun he => hij.ne (e.injective (hx he))
    exact Nat.add_lt_add_right (lt_of_le_of_ne hl hn.symm) 1
  refine ⟨e, hd, fun i => ?_⟩
  let t := x (e i) + 1
  have hi := (Tuple.lt_card_ge_iff_apply_ge_of_antitone _ t hd.antitone i).2 le_rfl
  apply (Tuple.lt_card_ge_iff_apply_ge_of_antitone b t hb i).1
  let f : {j // t ≤ x (e j) + 1} → {j // t ≤ b j} :=
    fun j => ⟨e j, j.property.trans (hfit (e j))⟩
  exact hi.trans_le (Fintype.card_le_of_injective f (fun j l he =>
    Subtype.ext (e.injective (congrArg Subtype.val he))))

/-- Bounds on the unreduced integer sum. The upper bound follows by applying
the maximality of the greedy profile to the sorted representatives plus one. -/
theorem lift_sum_bounds {k : ℕ} (b x : Fin (k + 1) → ℕ) (hb : Antitone b)
    (hx : Function.Injective x) (hfit : ∀ i, x i < b i) :
    (k + 1).choose 2 ≤ ∑ i, x i ∧
      (∑ i, x i) + (k + 1) ≤ ∑ i, greedySizes b i := by
  obtain ⟨e, hd, hle⟩ := sorted_profile b x hb hx hfit
  refine ⟨choose_le_sum_of_injective x hx, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => le_greedySizes b _ hd hle i)
  simpa only [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h

/-- Number of integers in the bounding interval when the last greedy term is positive. -/
def width {k : ℕ} (b : Fin (k + 1) → ℕ) : ℕ :=
  (∑ i, greedySizes b i) - (k + 2).choose 2 + 1

/-- All the modular sums are images of consecutive integers starting at choose(n,2),
including intervals which cross residue zero. -/
theorem sums_subset_interval {p k : ℕ} [NeZero p] (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hp : b 0 ≤ p) :
    distinctSums (fun i => initial p (b i)) ⊆
      (Finset.range (width b)).image (fun t : ℕ => (((k + 1).choose 2 + t : ℕ) : ZMod p)) := by
  intro z hz
  obtain ⟨v, hv, hi, rfl⟩ := (mem_distinctSums _ _).mp hz
  let x := fun i => (v i).val
  have hfit : ∀ i, x i < b i := fun i =>
    val_lt_of_mem_initial ((hb (Fin.zero_le i)).trans hp) (hv i)
  obtain ⟨hlo, hhi⟩ := lift_sum_bounds b x hb ((ZMod.val_injective p).comp hi) hfit
  let L := (k + 1).choose 2
  have hchoose : (k + 2).choose 2 = (k + 1) + L := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k + 1) 1
  refine Finset.mem_image.mpr ⟨(∑ i, x i) - L, Finset.mem_range.mpr ?_, ?_⟩
  · unfold width
    rw [hchoose]
    change L ≤ ∑ i, x i at hlo
    omega
  · change ((L + ((∑ i, x i) - L) : ℕ) : ZMod p) = _
    rw [Nat.add_sub_of_le hlo, Nat.cast_sum]
    simp only [x, ZMod.natCast_zmod_val]

theorem initial_upper_bound {p k : ℕ} [NeZero p] (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hp : b 0 ≤ p) :
    (distinctSums (fun i => initial p (b i))).card ≤ min p (width b) := by
  apply le_min
  · simpa only [ZMod.card] using Finset.card_le_univ (distinctSums (fun i => initial p (b i)))
  · exact (Finset.card_le_card (sums_subset_interval b hb hp)).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)

/-- Exact cardinality for the explicit family, using the paper-facing lower bound. -/
theorem initial_exact {p k : ℕ} (hp : p.Prime) (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hcap : b 0 ≤ p) (hlast : 0 < greedySizes b (Fin.last k)) :
    (distinctSums (fun i => initial p (b i))).card = min p (width b) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : (fun i => (initial p (b i)).card) = b :=
    funext fun i => card_initial ((hb (Fin.zero_le i)).trans hcap)
  have hpos := greedySizes_pos b hlast
  have hn : ∀ i, (initial p (b i)).Nonempty := fun i =>
    Finset.card_pos.mp ((hpos i).trans_le ((greedySizes_le b i).trans_eq (congrFun hc i).symm))
  have h := theorem_4_5 hp (fun i => initial p (b i)) hn (by change Antitone (fun i => (initial p (b i)).card); rwa [hc]) (by rwa [hc])
  rw [hc, ← Nat.cast_sum] at h
  have hmin : (k + 2).choose 2 ≤ ∑ i, greedySizes b i := staircase_sum_le _ (greedySizes_strictAnti b hlast) hpos
  apply le_antisymm (initial_upper_bound b hb hcap)
  unfold width
  exact_mod_cast (show min (p : ℤ) (((∑ i, greedySizes b i) - (k + 2).choose 2 + 1 : ℕ) : ℤ) ≤
      ((distinctSums (fun i => initial p (b i))).card : ℤ) by
    simpa only [Nat.cast_add, Nat.cast_sub hmin, Nat.cast_one] using h)

/-- For each admissible tuple of sizes the same explicit intervals attain the bound. -/
theorem theorem_4_5_sharp {p k : ℕ} (hp : p.Prime) (b : Fin (k + 1) → ℕ)
    (hcap : b 0 ≤ p) (hb : Antitone b) (hlast : 0 < greedySizes b (Fin.last k)) :
    ∃ A : Fin (k + 1) → Finset (ZMod p), (∀ i, (A i).card = b i) ∧
      (distinctSums A).card = min p ((∑ i, greedySizes b i) - (k + 2).choose 2 + 1) :=
  ⟨fun i => initial p (b i), fun i => card_initial ((hb (Fin.zero_le i)).trans hcap),
    initial_exact hp b hb hcap hlast⟩

/-- In the unsaturated range the whole modular interval is attained. -/
theorem unsaturated_interval {p k : ℕ} (hp : p.Prime) (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hcap : b 0 ≤ p) (hlast : 0 < greedySizes b (Fin.last k))
    (hw : width b ≤ p) :
    distinctSums (fun i => initial p (b i)) =
      (Finset.range (width b)).image (fun t : ℕ => (((k + 1).choose 2 + t : ℕ) : ZMod p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Finset.eq_of_subset_of_card_le (sums_subset_interval b hb hcap)
  rw [initial_exact hp b hb hcap hlast, min_eq_right hw]
  exact Finset.card_image_le.trans (Finset.card_range _).le

theorem saturated_univ {p k : ℕ} [Fact p.Prime] (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hcap : b 0 ≤ p) (hlast : 0 < greedySizes b (Fin.last k))
    (hw : p ≤ width b) : distinctSums (fun i => initial p (b i)) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [initial_exact Fact.out b hb hcap hlast, min_eq_left hw, Finset.card_univ, ZMod.card]

/-- If the greedy profile reaches zero, these nested intervals have no transversal. -/
theorem infeasible_empty {p k : ℕ} [NeZero p] (b : Fin (k + 1) → ℕ)
    (hb : Antitone b) (hcap : b 0 ≤ p) (hz : greedySizes b (Fin.last k) = 0) :
    distinctSums (fun i => initial p (b i)) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z h
  obtain ⟨v, hv, hi, _⟩ := (mem_distinctSums _ _).mp h
  obtain ⟨e, hd, hle⟩ := sorted_profile b (fun i => (v i).val) hb ((ZMod.val_injective p).comp hi)
    (fun i => val_lt_of_mem_initial ((hb (Fin.zero_le i)).trans hcap) (hv i))
  have h := le_greedySizes b _ hd hle (Fin.last k)
  rw [hz] at h
  omega

end MathPapers.Combinatorics.AlonSharp
