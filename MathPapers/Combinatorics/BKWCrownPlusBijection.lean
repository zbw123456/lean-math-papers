import MathPapers.Combinatorics.BKWCrownPlusLift

/-! The fixed squares of order p+1 are precisely complete mappings of the
prime field together with a nonzero offset. Each has the old signed weight. -/
namespace MathPapers.Combinatorics.BKWCrownPlusBijection

open Equiv Finset BKWCrownPlusAction BKWCrownPlusFill BKWCrownPlusLift
open BKWCrownFunction (Complete)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

theorem fixed_ext (s t : Fixed p)
    (base : ∀ j, s.val.val (some 0) j = t.val.val (some 0) j)
    (side : s.val.val none (some 0) = t.val.val none (some 0)) : s = t := by
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  rcases i with _|i
  · rcases j with _|j
    · exact (s.val.property.2.2 _).trans (t.val.property.2.2 _).symm
    · have h := (covar s j none (some 0)).trans
        ((congrArg (shift j) side).trans (covar t j none (some 0)).symm)
      simpa [shift] using h
  · have h := (covar s i (some 0) ((shift i).symm j)).trans
      ((congrArg (shift i) (base _)).trans (covar t i (some 0) ((shift i).symm j)).symm)
    rw [Equiv.apply_symm_apply,show shift i (some 0) = some i by simp [shift]] at h
    exact h

theorem restore (s : Fixed p) (odd : 2 < p) :
    lift (extract s odd) (hole s) = s := by
  apply fixed_ext
  · rintro (_|x)
    · change some (0 + f s (hole s).val) = _
      rw [zero_add,right]
    · change (if x-0 = (hole s).val then none else some (0 + f s (x-0))) = _
      rw [sub_zero,zero_add]
      split_ifs with h
      · exact h ▸ (hole_value s).symm
      · exact (filled s h).symm
  · change some (0 + (f s (hole s).val - (hole s).val)) = _
    rw [zero_add,bottom s odd]

theorem hole_lift (u : Complete p) (a : Offset p) : hole (lift u a) = a := by
  apply Subtype.ext
  apply Option.some.inj
  apply ((lift u a).val.property.1 (some 0)).1
  rw [hole_value]
  change none = entry u a (some 0) (some a.val)
  simp [entry]

theorem extract_lift (u : Complete p) (a : Offset p) (odd : 2 < p) :
    extract (lift u a) odd = u := by
  apply Subtype.ext
  funext x
  change f (lift u a) x = u.val x
  apply Option.some.inj
  by_cases eq : x=a.val
  · have r := right (lift u a)
    rw [hole_lift] at r
    rw [eq,←r]
    change some (0 + u.val a.val) = _
    rw [zero_add]
  · have ne : x ≠ (hole (lift u a)).val := by rwa [hole_lift]
    rw [←filled _ ne]
    change entry u a (some 0) (some x) = _
    simp [entry,eq]

noncomputable def correspondence (odd : 2 < p) : Fixed p ≃ Complete p × Offset p where
  toFun s := (extract s odd,hole s)
  invFun v := lift v.1 v.2
  left_inv s := restore s odd
  right_inv v := Prod.ext (extract_lift v.1 v.2 odd) (hole_lift _ _)

theorem count_offsets : Fintype.card (Offset p) = p-1 := by
  unfold Offset
  rw [Fintype.card_subtype_compl (fun x : ZMod p => x=0)]
  simp

theorem weighted (odd : 2 < p) :
    (∑ s : Square p, ((parity s : ℤ) : ZMod p)) =
      -(∑ u : Complete p, ((BKWCrownFixed.weight u : ℤ) : ZMod p)) := by
  rw [sum_fixed,←(correspondence odd).symm.sum_comp (fun s => ((parity s.val : ℤ) : ZMod p)),
    Fintype.sum_prod_type]
  change (∑ u : Complete p, ∑ a : Offset p, ((parity (lift u a).val : ℤ) : ZMod p)) = _
  have minus : (↑(p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),CharP.cast_eq_zero (ZMod p) p,Nat.cast_one,zero_sub]
  simp only [parity_lift odd,sum_const,card_univ,count_offsets,nsmul_eq_mul,minus,
    neg_one_mul,sum_neg_distrib]

theorem nonzero (odd : 2 < p) : (∑ s : Square p, ((parity s : ℤ) : ZMod p)) ≠ 0 := by
  rw [weighted odd]
  exact neg_ne_zero.mpr (BKWCrownFixed.complete_nonzero odd)

end MathPapers.Combinatorics.BKWCrownPlusBijection
