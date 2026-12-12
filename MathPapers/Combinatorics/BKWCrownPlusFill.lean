import MathPapers.Combinatorics.BKWCrownPlusAction

/-! Recover the missing difference from row zero. The potential discrepancy
between the completed row and column vanishes by summing both permutations. -/
namespace MathPapers.Combinatorics.BKWCrownPlusFill

open Equiv Finset BKWCrownPlusAction
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Offset (p : ℕ) [Fact p.Prime] := {a : ZMod p // a ≠ 0}

theorem hole_exists (s : Fixed p) : ∃ a : Offset p, s.val.val (some 0) (some a.val) = none := by
  obtain ⟨x,h⟩ := (s.val.property.1 (some 0)).2 none
  cases x with
  | none =>
    have eq := (s.val.property.2.1 none).1 (h.trans (s.val.property.2.2 none).symm)
    contradiction
  | some a =>
    have ne : a ≠ 0 := by
      intro eq
      subst a
      rw [s.val.property.2.2] at h
      contradiction
    exact ⟨⟨a,ne⟩,h⟩

noncomputable def hole (s : Fixed p) : Offset p := (hole_exists s).choose

theorem hole_value (s : Fixed p) : s.val.val (some 0) (some (hole s).val) = none :=
  (hole_exists s).choose_spec

noncomputable def f (s : Fixed p) : Perm (ZMod p) := removeNone (row s.val (some 0))
noncomputable def g (s : Fixed p) : Perm (ZMod p) := removeNone (col s.val (some 0))

theorem right (s : Fixed p) : s.val.val (some 0) none = some (f s (hole s).val) :=
  (removeNone_none (row s.val (some 0)) (hole_value s)).symm

theorem filled (s : Fixed p) {x : ZMod p} (ne : x ≠ (hole s).val) :
    s.val.val (some 0) (some x) = some (f s x) := by
  refine (removeNone_some (row s.val (some 0)) ?_).symm
  change ∃ y, s.val.val (some 0) (some x) = some y
  cases h : s.val.val (some 0) (some x) with
  | some y => exact ⟨y,rfl⟩
  | none => exact (ne (Option.some.inj ((s.val.property.1 _).1 (h.trans (hole_value s).symm)))).elim

theorem normalized (s : Fixed p) : f s 0 = 0 :=
  Option.some.inj ((filled s (hole s).property.symm).symm.trans (s.val.property.2.2 _))

theorem complement_off (s : Fixed p) {x : ZMod p} (ne : x ≠ (hole s).val) :
    g s (-x) = f s x - x := by
  have v := covar s (-x) (some 0) (some x)
  rw [filled s ne] at v
  have eq : s.val.val (some (-x)) (some 0) = some (f s x - x) := by
    simpa [shift,sub_eq_add_neg] using v
  exact Option.some.inj ((removeNone_some (col s.val (some 0)) ⟨_,eq⟩).trans eq)

theorem sum_all (odd : 2 < p) : (∑ x : ZMod p, x) = 0 := by
  have nz : (2 : ZMod p) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 2) odd)
    simpa using h
  have h : -(∑ x : ZMod p, x) = ∑ x : ZMod p, x := by
    rw [←sum_neg_distrib]
    exact Equiv.sum_comp (Equiv.neg _) id
  apply (mul_eq_zero.mp (show (2 : ZMod p) * (∑ x : ZMod p, x) = 0 by
    rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h)).resolve_left nz

theorem complement (s : Fixed p) (odd : 2 < p) (x : ZMod p) :
    g s (-x) = f s x - x := by
  by_cases ne : x ≠ (hole s).val
  · exact complement_off s ne
  have sums : (∑ j, g s (-j)) = ∑ j, (f s j - j) := by
    have e : (∑ j, g s (-j)) = ∑ j : ZMod p, j :=
      Equiv.sum_comp ((Equiv.neg _).trans (g s)) id
    have d : (∑ j, f s j) = ∑ j : ZMod p, j := Equiv.sum_comp (f s) id
    rw [e,sum_sub_distrib,d,sum_all odd,sub_zero]
  rw [←add_sum_erase _ _ (mem_univ x),←add_sum_erase _ (fun j => f s j - j) (mem_univ x)] at sums
  have eq : (∑ j ∈ univ.erase x, g s (-j)) = ∑ j ∈ univ.erase x, (f s j - j) :=
    sum_congr rfl fun j hj => complement_off s ((mem_erase.mp hj).1.trans_eq (not_ne_iff.mp ne))
  rw [eq] at sums
  exact add_right_cancel sums

theorem bottom (s : Fixed p) (odd : 2 < p) :
    s.val.val none (some 0) = some (f s (hole s).val - (hole s).val) := by
  have h := covar s (-(hole s).val) (some 0) (some (hole s).val)
  rw [hole_value] at h
  have v : s.val.val (some (-(hole s).val)) (some 0) = none := by simpa [shift] using h
  rw [←complement s odd]
  exact (removeNone_none (col s.val (some 0)) v).symm

noncomputable def extract (s : Fixed p) (odd : 2 < p) : BKWCrownFunction.Complete p := by
  refine ⟨f s,normalized s,(f s).bijective,?_⟩
  have eq : (fun x => x - f s x) = fun x => -g s (-x) := by
    funext x
    rw [complement s odd,neg_sub]
  rw [eq]
  exact (Equiv.neg _).bijective.comp ((g s).bijective.comp (Equiv.neg _).bijective)

end MathPapers.Combinatorics.BKWCrownPlusFill
