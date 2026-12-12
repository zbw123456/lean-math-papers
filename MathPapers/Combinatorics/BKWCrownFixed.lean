import MathPapers.Combinatorics.BKWCrownFunction

/-! Recentring preserves the product of the two signs. On the fixed points
the signs give a Jacobi sum for the multiplier character. -/
namespace MathPapers.Combinatorics.BKWCrownFixed

open BKWCrownOrbit BKWCrownCharacter BKWCrownFunction Equiv Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def first (f : Complete p) : Perm (ZMod p) := Equiv.ofBijective f.val f.property.2.1
noncomputable def second (f : Complete p) : Perm (ZMod p) :=
  Equiv.ofBijective (fun x => x - f.val x) f.property.2.2
noncomputable def weight (f : Complete p) : ℤˣ := (first f).sign * (second f).sign

theorem translate_sign (s t : ZMod p) :
    (Equiv.addRight (s+t)).sign = (Equiv.addRight s).sign * (Equiv.addRight t).sign := by
  have eq : Equiv.addRight (s+t) = (Equiv.addRight s).trans (Equiv.addRight t) :=
    Equiv.ext fun x => (add_assoc x s t).symm
  rw [eq, Perm.sign_trans]
  ac_rfl

theorem shift_sign (s : ZMod p) (f : Complete p) :
    weight (shift s f) = weight f * (Equiv.addRight (-s)).sign := by
  have a : first (shift s f) = ((Equiv.addRight s).trans (first f)).trans
      (Equiv.addRight (-f.val s)) := by
    apply Equiv.ext
    intro x
    exact sub_eq_add_neg _ _
  have b : second (shift s f) = ((Equiv.addRight s).trans (second f)).trans
      (Equiv.addRight (f.val s - s)) := by
    apply Equiv.ext
    intro x
    change x - (f.val (x+s) - f.val s) = x+s - f.val (x+s) + (f.val s - s)
    abel
  have c := translate_sign (-f.val s) (f.val s - s)
  rw [show -f.val s + (f.val s - s) = -s by abel] at c
  simp only [weight, a, b, Perm.sign_trans, c]
  calc
    _ = _ * ((Equiv.addRight s).sign * (Equiv.addRight s).sign) :=
      show _ = ((first f).sign * (second f).sign *
        ((Equiv.addRight (-f.val s)).sign * (Equiv.addRight (f.val s - s)).sign)) *
        ((Equiv.addRight s).sign * (Equiv.addRight s).sign) by ac_rfl
    _ = _ := by rw [Int.units_mul_self, mul_one]

theorem even_translation (odd : 2 < p) (s : ZMod p) : (Equiv.addRight s).sign = 1 := by
  have two : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt (n := p) odd
    change (2 : ZMod p).val = 2 at h
    intro hz
    simp [hz] at h
  have split : s / 2 + s / 2 = s := by rw [←two_mul, mul_div_cancel₀ _ two]
  exact (congrArg (fun x : ZMod p => (Equiv.addRight x).sign) split.symm).trans
    ((translate_sign _ _).trans (Int.units_mul_self _))

theorem linear_sign (k : Slope p) :
    (weight (linear k) : ℤ) = character (ZMod p) k.val * character (ZMod p) (1-k.val) := by
  let u := Units.mk0 _ k.property.1
  let v := Units.mk0 _ k.property.2
  have a : first (linear k) = MulAction.toPermHom (ZMod p)ˣ (ZMod p) u := Equiv.ext fun _ => rfl
  have b : second (linear k) = MulAction.toPermHom (ZMod p)ˣ (ZMod p) v := by
    apply Equiv.ext
    intro x
    exact (one_sub_mul k.val x).symm
  rw [weight, a, b, ← show (u : ZMod p) = k.val from rfl, character_unit u]
  exact congrArg (fun z : ℤ => (multiplier (ZMod p) u : ℤ) * z) (character_unit v).symm

theorem complete_sum (odd : 2 < p) :
    (∑ f : Complete p, ((weight f : ℤ) : ZMod p)) =
      ((∑ x : ZMod p, character (ZMod p) x * character (ZMod p) (1-x) : ℤ) : ZMod p) := by
  let χ := character (ZMod p)
  have stable (s : Translations p) (f : Complete p) :
      ((weight (s • f) : ℤ) : ZMod p) = ((weight f : ℤ) : ZMod p) := by
    change ((weight (shift s.toAdd f) : ℤ) : ZMod p) = _
    rw [shift_sign, even_translation odd, mul_one]
  rw [fixed_weight (fun f : Complete p => ((weight f : ℤ) : ZMod p)) stable]
  rw [←(classification p).symm.sum_comp (fun a : Fixed p => ((weight a.val : ℤ) : ZMod p))]
  change (∑ k : Slope p, ((weight (linear k) : ℤ) : ZMod p)) = _
  simp only [linear_sign, Int.cast_sum]
  let good := fun x : ZMod p => x ≠ 0 ∧ 1-x ≠ 0
  have restrict : (∑ x : ZMod p, ((χ x * χ (1-x) : ℤ) : ZMod p)) =
      ∑ x ∈ univ.filter good, ((χ x * χ (1-x) : ℤ) : ZMod p) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx bad
    by_cases h : x = 0
    · simp [h, χ.map_zero]
    · have h' : 1-x = 0 := by
        by_contra hn
        exact bad (mem_filter.mpr ⟨hx,h,hn⟩)
      simp [h', χ.map_zero]
  rw [restrict, Finset.sum_subtype (p := good) _ (fun _ => by simp)]

theorem complete_nonzero (odd : 2 < p) :
    (∑ f : Complete p, ((weight f : ℤ) : ZMod p)) ≠ 0 := by
  rw [complete_sum odd]
  exact residue_ne_zero odd _ quadratic

end MathPapers.Combinatorics.BKWCrownFixed
