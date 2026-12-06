import MathPapers.Combinatorics.VectorSpaceSums
import Mathlib.Data.Nat.Choose.Lucas

/-! # Attaining the Hopf–Stiefel bound by coordinate initial segments

Coordinate zero is the least significant digit. Vector addition reduces each
digit independently. Lucas's congruence relates these digits to equation (8).
-/

open scoped Pointwise
open MathPapers.Combinatorics.AlonHopfStiefel

namespace MathPapers.Combinatorics.AlonDigit

def digits (p : ℕ) : (d : ℕ) → ℕ → Fin d → ZMod p
  | 0, _ => Fin.elim0
  | d + 1, n => Fin.cons (n : ZMod p) (digits p d (n / p))

def value (p : ℕ) : {d : ℕ} → (Fin d → ZMod p) → ℕ
  | 0, _ => 0
  | d + 1, x => (x 0).val + p * @value p d (Fin.tail x)

def initial (p d r : ℕ) : Finset (Fin d → ZMod p) :=
  (Finset.range r).image (digits p d)

/-- The ith coordinate is the residue of the quotient by p ^ i. -/
theorem digits_apply (p : ℕ) {d : ℕ} (n : ℕ) (i : Fin d) :
    digits p d n i = ((n / p ^ i.val : ℕ) : ZMod p) := by
  induction d generalizing n with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [digits]
    · simpa only [digits, Fin.cons_succ, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        using ih (n / p) j

theorem value_digits {p : ℕ} [NeZero p] {d n : ℕ} (hn : n < p ^ d) :
    value p (digits p d n) = n := by
  induction d generalizing n with
  | zero =>
    change 0 = n
    exact (Nat.lt_one_iff.mp (by simpa using hn)).symm
  | succ d ih =>
    have hdiv : n / p < p ^ d := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (by simpa [pow_succ] using hn)
    simp only [digits, value, Fin.cons_zero, Fin.tail_cons, ZMod.val_natCast, ih hdiv, Nat.mod_add_div]

theorem digits_value {p : ℕ} [NeZero p] {d : ℕ} (x : Fin d → ZMod p) :
    digits p d (value p x) = x := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    have h := ZMod.val_lt (x 0)
    simp only [value, digits, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val, Nat.add_mul_div_left _ _ (NeZero.pos p),
      Nat.div_eq_of_lt h, zero_add, ih, Fin.cons_self_tail]

theorem card_initial {p d r : ℕ} [NeZero p] (hr : r ≤ p ^ d) : (initial p d r).card = r := by
  unfold initial
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy he
  simpa only [value_digits ((Finset.mem_range.mp hx).trans_le hr),
    value_digits ((Finset.mem_range.mp hy).trans_le hr)] using congrArg (value p) he

/-- Pascal's recurrence propagates the divisibility condition to every higher degree. -/
theorem condition_succ {p r s n : ℕ} (h : hopfStiefelCondition p r s n) :
    hopfStiefelCondition p r s (n + 1) := by
  rw [condition_iff_eq_eight] at h ⊢
  intro k hlo hhi
  cases k with
  | zero => simpa using h 0 (by omega) hhi
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact dvd_add (h k (by omega) (by omega)) (h (k + 1) (by omega) hhi)

theorem condition_of_beta_le {p r s n : ℕ} (hn : beta p r s ≤ n) : hopfStiefelCondition p r s n := by
  induction n, hn using Nat.le_induction with
  | base => exact beta_spec _ _ _
  | succ _ _ ih => exact condition_succ ih

/-- Appending a low digit without a carry preserves nondivisibility of the binomial. -/
theorem append_no_carry {p n k i j : ℕ} [hp : Fact p.Prime] (hij : i + j < p)
    (hhi : ¬ p ∣ n.choose k) : ¬ p ∣ (i + j + p * n).choose (j + p * k) := by
  have hj : j < p := by omega
  have hlo : ¬ p ∣ (i + j).choose j := by
    intro h
    have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr h
    exact (MathPapers.Combinatorics.Alon.binomial_cast_ne_zero hp.out (a := j) (b := i)
      (by omega)) (by simpa only [add_comm j i] using hz)
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := i + j + p * n) (k := j + p * k) (p := p)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hij, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hij, Nat.div_eq_of_lt hj, zero_add] at hc
  exact fun h => (hp.out.dvd_mul.mp ((hc.dvd_iff (dvd_refl p)).mp h)).elim hlo hhi

/-- Conversely, nondivisibility forces no units-digit carry, and survives removal of that digit. -/
theorem strip_no_carry {p a b : ℕ} [hp : Fact p.Prime] (h : ¬ p ∣ (a + b).choose b) :
    a % p + b % p < p ∧ ¬ p ∣ (a / p + b / p).choose (b / p) := by
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + b) (k := b) (p := p)
  have hn := fun hd => h ((hc.dvd_iff (dvd_refl p)).mpr hd)
  have hlow : b % p ≤ (a + b) % p := by
    by_contra! ht
    apply hn
    simp [Nat.choose_eq_zero_of_lt ht]
  have hnc : a % p + b % p < p := by
    by_contra! hcarry
    have he := Nat.add_mod_add_of_le_add_mod hcarry
    have ha := Nat.mod_lt a hp.out.pos
    omega
  refine ⟨hnc, fun hd => hn (dvd_mul_of_dvd_right ?_ _)⟩
  simpa only [Nat.add_div_eq_of_add_mod_lt hnc] using hd

/-- Lucas's no-carry criterion for all positions of two d-digit inputs. -/
theorem no_carry_iff {p d a b : ℕ} [hp : Fact p.Prime] (ha : a < p ^ d) (hb : b < p ^ d) :
    (¬ p ∣ (a + b).choose b) ↔
      ∀ i : Fin d, a / p ^ i.val % p + b / p ^ i.val % p < p := by
  induction d generalizing a b with
  | zero =>
    have h₁ : a = 0 := Nat.lt_one_iff.mp (by simpa using ha)
    have h₂ : b = 0 := Nat.lt_one_iff.mp (by simpa using hb)
    simp [h₁, h₂, hp.out.not_dvd_one]
  | succ d ih =>
    have ha' := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (show a < p ^ d * p by simpa [pow_succ] using ha)
    have hb' := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (show b < p ^ d * p by simpa [pow_succ] using hb)
    have htail := ih ha' hb'
    constructor
    · intro h i
      obtain ⟨hl, hh⟩ := strip_no_carry h
      refine Fin.cases (by simpa using hl) (fun j => ?_) i
      simpa only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using htail.mp hh j
    · intro h
      have hl : a % p + b % p < p := by simpa using h 0
      have hh := htail.mpr (fun j => by
        simpa only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using h j.succ)
      have he : a % p + b % p + p * (a / p + b / p) = a + b := by
        rw [Nat.mul_add]
        have h₁ := Nat.mod_add_div a p
        have h₂ := Nat.mod_add_div b p
        omega
      simpa only [he, Nat.mod_add_div] using append_no_carry hl hh

theorem digits_add_of_no_carry {p a b : ℕ} [Fact p.Prime] (d : ℕ) (h : ¬ p ∣ (a + b).choose b) :
    digits p d a + digits p d b = digits p d (a + b) := by
  induction d generalizing a b with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    obtain ⟨hl, hh⟩ := strip_no_carry h
    funext t
    refine Fin.cases ?_ (fun i => ?_) t
    · simp [digits, Nat.cast_add]
    · simpa only [Pi.add_apply, digits, Fin.cons_succ, Nat.add_div_eq_of_add_mod_lt hl]
        using congrFun (ih hh) i

/-- Shrink the two representatives digit by digit without changing their vector sum.
The resulting ordinary integer sum has no carries and a nonzero binomial modulo p. -/
theorem split_value_add {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (x y : Fin d → ZMod p) :
    ∃ a ≤ value p x, ∃ b ≤ value p y, a + b = value p (x + y) ∧ ¬ p ∣ (a + b).choose b := by
  induction d with
  | zero => exact ⟨0, le_rfl, 0, le_rfl, rfl, by simpa using hp.out.not_dvd_one⟩
  | succ d ih =>
    obtain ⟨a, ha, b, hb, he, hcoeff⟩ := ih (Fin.tail x) (Fin.tail y)
    let z := (x 0 + y 0).val
    let i := min (x 0).val z
    let j := z - i
    have hi : i ≤ (x 0).val := min_le_left _ _
    have hiz : i ≤ z := min_le_right _ _
    have hij : i + j = z := Nat.add_sub_of_le hiz
    have hz : z ≤ (x 0).val + (y 0).val := ZMod.val_add_le _ _
    have hj : j ≤ (y 0).val := by dsimp [j, i]; omega
    have heq : (i + p * a) + (j + p * b) = i + j + p * (a + b) := by ring
    refine ⟨i + p * a, Nat.add_le_add hi (Nat.mul_le_mul_left p ha),
      j + p * b, Nat.add_le_add hj (Nat.mul_le_mul_left p hb), ?_, ?_⟩
    · rw [heq, hij, he]
      rfl
    · rw [heq]
      exact append_no_carry (p := p) (hij.trans_lt (ZMod.val_lt _)) hcoeff

theorem sum_subset_initial {p d r s : ℕ} [Fact p.Prime] (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    initial p d r + initial p d s ⊆ initial p d (beta p r s) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  obtain ⟨a, ha, b, hb, he, hn⟩ := split_value_add (digits p d u) (digits p d v)
  rw [value_digits (hu'.trans_le hr)] at ha
  rw [value_digits (hv'.trans_le hs)] at hb
  refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_, digits_value _⟩
  rw [← he]
  by_contra! hlarge
  have h := (condition_iff_eq_eight p r s (a + b)).mp (condition_of_beta_le hlarge)
  exact hn (h b (by omega) (by omega))

/-- Each target index has concrete summands given by a failed test in equation (8). -/
theorem initial_subset_sum {p d r s : ℕ} [Fact p.Prime] :
    initial p d (beta p r s) ⊆ initial p d r + initial p d s := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k, hk, ha, hb, hc⟩ := witness_of_lt_beta (Finset.mem_range.mp hn)
  have he := Nat.sub_add_cancel hk
  exact Finset.mem_add.mpr ⟨_, Finset.mem_image.mpr ⟨n - k, Finset.mem_range.mpr ha, rfl⟩,
    _, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hb, rfl⟩,
    by simpa only [he] using digits_add_of_no_carry (p := p) (a := n - k) (b := k) d (by rwa [he])⟩

theorem initial_add_initial {p d r s : ℕ} [Fact p.Prime] (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    initial p d r + initial p d s = initial p d (beta p r s) :=
  Finset.Subset.antisymm (sum_subset_initial hr hs) initial_subset_sum

/-- No wrap beyond the d available digits: at index p ^ d the next digit would be 1. -/
theorem beta_le_capacity {p d r s : ℕ} [hp : Fact p.Prime] (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    beta p r s ≤ p ^ d := by
  by_contra! h
  obtain ⟨k, hk, ha, hb, hc⟩ := witness_of_lt_beta h
  have he := Nat.sub_add_cancel hk
  have hsum := digits_add_of_no_carry (p := p) (a := p ^ d - k) (b := k) (d + 1) (by rwa [he])
  rw [he] at hsum
  have htop := congrFun hsum (Fin.last d)
  simp only [Pi.add_apply, digits_apply, Fin.val_last, Nat.div_eq_of_lt (ha.trans_le hr),
    Nat.div_eq_of_lt (hb.trans_le hs), Nat.div_self (pow_pos hp.out.pos d), Nat.cast_zero,
    Nat.cast_one, add_zero] at htop
  exact zero_ne_one htop

theorem initial_full {p : ℕ} [Fact p.Prime] (d : ℕ) : initial p d (p ^ d) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [card_initial le_rfl, ZMod.card]

theorem full_add_initial {p d s : ℕ} [hp : Fact p.Prime] (hpos : 0 < s) (hs : s ≤ p ^ d) :
    initial p d (p ^ d) + initial p d s = Finset.univ := by
  have hl := max_le_beta hp.out (pow_pos hp.out.pos d) hpos
  have hu := beta_le_capacity (p := p) (d := d) le_rfl hs
  rw [initial_add_initial le_rfl hs, show beta p (p ^ d) s = p ^ d by omega, initial_full]

/-- For admissible lengths, the resulting segment has the asserted length as well as the asserted elements. -/
theorem initial_attainment {p d r s : ℕ} [Fact p.Prime] (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    (initial p d r).card = r ∧ (initial p d s).card = s ∧
      initial p d r + initial p d s = initial p d (beta p r s) ∧
      (initial p d r + initial p d s).card = beta p r s := by
  have he := initial_add_initial hr hs
  exact ⟨card_initial hr, card_initial hs, he, he ▸ card_initial (beta_le_capacity hr hs)⟩

theorem feasible_iff {p d r s : ℕ} [Fact p.Prime] :
    (∃ A B : Finset (Fin d → ZMod p), A.card = r ∧ B.card = s ∧
      A + B = initial p d (beta p r s) ∧ (A + B).card = beta p r s) ↔ r ≤ p ^ d ∧ s ≤ p ^ d := by
  constructor
  · rintro ⟨A, B, rfl, rfl, _, _⟩
    have hsize : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]
    exact ⟨hsize ▸ Finset.card_le_univ A, hsize ▸ Finset.card_le_univ B⟩
  · rintro ⟨hr, hs⟩
    exact ⟨_, _, initial_attainment hr hs⟩

theorem sharp_for_all_sizes (p r s : ℕ) [hp : Fact p.Prime] :
    ∃ d, ∃ A B : Finset (Fin d → ZMod p), A.card = r ∧ B.card = s ∧
      A + B = initial p d (beta p r s) ∧ (A + B).card = beta p r s := by
  let d := max r s
  have h : d ≤ p ^ d := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hp.out.two_le _)
  exact ⟨d, feasible_iff.mpr ⟨(le_max_left r s).trans h, (le_max_right r s).trans h⟩⟩

/-- Along any injective linear coordinate map the initial segments retain their sizes
and their sum is the image of the very same target segment. -/
theorem embedded_attainment {p d r s : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (f : (Fin d → ZMod p) →ₗ[ZMod p] V) (hf : Function.Injective f)
    (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    let I := fun t => (initial p d t).image f
    (I r).card = r ∧ (I s).card = s ∧ I r + I s = I (beta p r s) ∧ (I r + I s).card = beta p r s := by
  dsimp only
  have he := Finset.image_add f (s := initial p d r) (t := initial p d s)
  rw [← he, initial_add_initial hr hs]
  simp only [Finset.card_image_of_injective _ hf, card_initial hr, card_initial hs,
    card_initial (beta_le_capacity hr hs), and_self]

/-- The explicitly attained value is optimal among all pairs in the same ambient space. -/
theorem minimum_in_space {p d r s : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (f : (Fin d → ZMod p) →ₗ[ZMod p] V) (hf : Function.Injective f)
    (hr : r ≤ p ^ d) (hs : s ≤ p ^ d) :
    IsLeast {n : ℕ | ∃ A B : Finset V, A.card = r ∧ B.card = s ∧ (A + B).card = n} (beta p r s) := by
  obtain ⟨hA, hB, _, hsum⟩ := embedded_attainment f hf hr hs
  refine ⟨⟨_, _, hA, hB, hsum⟩, ?_⟩
  rintro _ ⟨A, B, rfl, rfl, rfl⟩
  exact MathPapers.Combinatorics.AlonVector.vector_space_sum_bound hp.out A B

/-- The finite span of any two inputs supplies a coordinate copy of sufficient dimension,
including when the ambient space has infinite dimension. -/
theorem coordinates_for_inputs {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (A B : Finset V) :
    ∃ d, ∃ f : (Fin d → ZMod p) →ₗ[ZMod p] V, Function.Injective f ∧
      A.card ≤ p ^ d ∧ B.card ≤ p ^ d := by
  classical
  let W := Submodule.span (ZMod p) (↑(A ∪ B) : Set V)
  letI : FiniteDimensional (ZMod p) W := FiniteDimensional.span_finset _ _
  let d := Module.finrank (ZMod p) W
  let e : W ≃ₗ[ZMod p] (Fin d → ZMod p) := (Module.finBasis (ZMod p) W).equivFun
  have cap (S : Finset V) (h : ∀ x ∈ S, x ∈ W) : S.card ≤ p ^ d := by
    obtain ⟨U, he⟩ := MathPapers.Combinatorics.AlonVector.lift_finset W S h
    rw [← he, Finset.card_image_of_injective _
        (show Function.Injective W.subtype.toAddMonoidHom from Subtype.val_injective),
      ← Finset.card_image_of_injective U e.injective]
    simpa [ZMod.card] using Finset.card_le_univ (U.image e)
  exact ⟨d, W.subtype.comp e.symm.toLinearMap, Subtype.val_injective.comp e.symm.injective,
    cap A (fun _ ha => Submodule.subset_span (Finset.mem_union_left B ha)),
    cap B (fun _ hb => Submodule.subset_span (Finset.mem_union_right A hb))⟩

theorem minimum_for_inputs {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (A B : Finset V) :
    IsLeast {n : ℕ | ∃ C D : Finset V, C.card = A.card ∧ D.card = B.card ∧ (C + D).card = n}
      (beta p A.card B.card) := by
  obtain ⟨_, f, hf, hr, hs⟩ := coordinates_for_inputs (p := p) A B
  exact minimum_in_space f hf hr hs

end MathPapers.Combinatorics.AlonDigit
