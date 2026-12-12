import MathPapers.Combinatorics.BKWLatinClassify

/-! A normalized order-seven square has a derangement in its second row.
The six short-cycle classes cancel. Each of the 120 long-cycle rows has
the same signed sum as the explicit shift by one. -/
namespace MathPapers.Combinatorics.BKWLatinSixReduction

open Finset Equiv BKWLatinBorder BKWLatinSign BKWLatinRelabel BKWLatinTrade BKWLatinTypes BKWLatinIndex BKWLatinClassify
open scoped BigOperators

set_option maxRecDepth 3000

theorem fixed_vanishes (q : P) (j : Idx) (h : q j = j) : fiberSum q = 0 := by
  haveI : IsEmpty (Fiber q) := ⟨fun r => by
    have e : (0 : Idx) = 1 := (r.val.val.val.property.2 j).injective ((read_zero r j).trans ((read_one r j).trans h).symm)
    exact (by decide : (0:Idx) ≠ 1) e⟩
  simp [fiberSum]

theorem wrong_first (q : P) (h : q 0 ≠ 1) : fiberSum q = 0 := by
  haveI : IsEmpty (Fiber q) := ⟨fun r => h ((read_one r 0).symm.trans (r.val.property 1))⟩
  simp [fiberSum]

theorem index_sum : (∑ q : P, fiberSum q) = ∑ k : Fin 720, fiberSum (pack k) := by
  rw [←Equiv.sum_comp Perm.decomposeFin.symm fiberSum,Fintype.sum_prod_type,Finset.sum_eq_single (1 : Idx)]
  · exact (Equiv.sum_comp (index 6).symm (fun p => fiberSum (Perm.decomposeFin.symm (1,p)))).symm
  · intro j _ hj
    exact sum_eq_zero fun p _ => wrong_first _ (by simpa using hj)
  · simp

theorem compare_rows (q t p : P) (zero : p 0=0) (one : p 1=1)
    (rel : ∀ i, q (p i) = p (t i)) : fiberSum q = fiberSum t := by
  let f : Fix 6 := ⟨p,zero⟩
  have eq : conjugate p t = q := by
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    simpa only [conjugate,Equiv.trans_apply,Equiv.symm_apply_apply] using (rel j).symm
  rw [←eq]
  exact (conjugate_sum f one t).symm

theorem classified_sum (k : Fin 720) : fiberSum (pack k) = if long k then fiberSum (rep 6) else 0 := by
  have good := classified k
  by_cases h : tag k < 840
  · obtain ⟨zero,one,rel⟩ := good.1 h
    have eq := compare_rows (pack k) (rep (kind k)) (symmetry k) zero one
      (fun j => (pack_correct k (symmetry k j)).trans (rel j))
    rw [eq]
    by_cases last : kind k = 6
    · simp [long,h,last]
    · have lt : (kind k).val < 6 := by
        have b := (kind k).isLt
        have ne : (kind k).val ≠ 6 := fun eq => last (Fin.ext eq)
        omega
      have stay : (⟨(kind k).val,lt⟩ : Fin 6).castSucc = kind k := Fin.ext rfl
      rw [←stay,short_vanishes]
      simp [long,h,last]
  · rw [fixed_vanishes (pack k) (fixedAt k) ((pack_correct _ _).trans (good.2 (Nat.le_of_not_gt h)))]
    simp [long,h]

theorem cast_count {n : ℕ} (f : Fin n → Bool) (m : ℕ)
    (h : (∑ i, if f i then (1:ℕ) else 0)=m) :
    (∑ i, if f i then (1:ℤ) else 0) = (m:ℤ) := by
  have lift := congrArg (fun x : ℕ => (x:ℤ)) h
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using lift

theorem reduced_sum : (∑ a : Reduced 6, (sign a.val.val : ℤ)) = 120 * fiberSum (Equiv.addRight (1 : Idx)) := by
  classical
  rw [←Fintype.sum_fiberwise (fun a : Reduced 6 => rowPerm a.val.val 1) (fun a => (sign a.val.val : ℤ))]
  change (∑ q : P, fiberSum q) = _
  rw [index_sum]
  simp only [classified_sum]
  have weight (k : Fin 720) : (if long k then fiberSum (rep 6) else 0) =
      (if long k then (1:ℤ) else 0) * fiberSum (rep 6) := by split <;> simp
  rw [Finset.sum_congr rfl (fun k _ => weight k),←sum_mul,cast_count long 120 long_count,long_is_shift]
  rfl

abbrev Shifted := {a : Reduced 6 // ∀ j, a.val.val.val 1 j = j+1}

noncomputable def shiftEquiv : Fiber (Equiv.addRight (1 : Idx)) ≃ Shifted where
  toFun r := ⟨r.val,fun j => DFunLike.congr_fun r.property j⟩
  invFun r := ⟨r.val,Equiv.ext r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shift_sum : fiberSum (Equiv.addRight (1 : Idx)) = ∑ r : Shifted, (sign r.val.val.val : ℤ) :=
  Equiv.sum_comp shiftEquiv (fun r => (sign r.val.val.val : ℤ))

end MathPapers.Combinatorics.BKWLatinSixReduction
