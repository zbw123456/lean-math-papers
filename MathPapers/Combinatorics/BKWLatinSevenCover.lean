import MathPapers.Combinatorics.BKWLatinSevenMasks
import Mathlib.Logic.Equiv.Fin.Basic

/-! The 49-bit union covers the board precisely when each column is a permutation. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCover

open Finset BKWLatinSevenFiber BKWLatinSevenMasks
open scoped BigOperators

def Clean (x : ℕ) : Prop := ∀ n, 49 ≤ n → x.testBit n = false

theorem clean_mask (r : Row) : Clean (mask r) := by
  intro n hn
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,hj⟩ := (mask_mem _ _).mp h
  exact (not_lt_of_ge hn) (hj ▸ address_lt j (r j))

theorem clean_above (r : Row) : Clean (above r) := by
  intro n hn
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,v,_,hj⟩ := (above_mem _ _).mp h
  exact (not_lt_of_ge hn) (hj ▸ address_lt j v)

theorem clean_and {x y : ℕ} (h : Clean x) : Clean (x &&& y) := by
  intro k hk
  simp [Nat.testBit_and,h k hk]

theorem clean_or {x y : ℕ} (h : Clean x) (g : Clean y) : Clean (x ||| y) := by
  intro k hk
  simp [Nat.testBit_or,h k hk,g k hk]

theorem clean_xor {x y : ℕ} (h : Clean x) (g : Clean y) : Clean (x ^^^ y) := by
  intro k hk
  simp [Nat.testBit_xor,h k hk,g k hk]

theorem parity_grid (x : ℕ) (clean : Clean x) : negUnit (parity x) = gridSign x := by
  rw [parity,mix_window]
  simp only [Nat.zero_add]
  change (∏ j ∈ range (49+15), negUnit (x.testBit j)) = _
  rw [prod_range_add]
  have hi : (∏ j ∈ range 15, negUnit (x.testBit (49+j))) = 1 :=
    prod_eq_one fun j _ => by simp [clean (49+j) (by omega),negUnit]
  rw [hi,mul_one,←Fin.prod_univ_eq_prod_range]
  rw [← finProdFinEquiv.prod_comp (fun j : Fin (7*7) => negUnit (x.testBit j.val)),
      Fintype.prod_prod_type]
  simp only [gridSign,address,finProdFinEquiv_apply_val,Nat.add_comm]

def collect : List Row → ℕ
  | [] => 0
  | r :: rs => mask r ||| collect rs

theorem collect_test (rs : List Row) (k : ℕ) :
    (collect rs).testBit k = true ↔ ∃ r ∈ rs, (mask r).testBit k = true := by
  induction rs with
  | nil => simp [collect]
  | cons r rs ih => simp [collect, Nat.testBit_or,ih]

theorem collect_clean (rs : List Row) : Clean (collect rs) := by
  induction rs with
  | nil => intro k _; simp [collect]
  | cons r rs ih => exact clean_or (clean_mask r) ih

theorem cover_iff (a : X → Row) :
    collect (List.ofFn a) = 2^49-1 ↔ ∀ j, Function.Bijective (fun i => a i j) := by
  constructor
  · intro h j
    apply Finite.surjective_iff_bijective.mp
    intro v
    have bit : (collect (List.ofFn a)).testBit (address j v) = true := by
      rw [h,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (address_lt _ _)
    obtain ⟨r,hr,hv⟩ := (collect_test _ _).mp bit
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i,by simpa only [mask_at,decide_eq_true_eq] using hv⟩
  · intro surj
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 49
    · rw [decide_eq_true hk]
      let j : X := ⟨k / 7,by omega⟩
      let v : X := ⟨k % 7, Nat.mod_lt _ (by decide)⟩
      obtain ⟨i,hi⟩ := (surj j).2 v
      apply (collect_test _ _).mpr
      refine ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,(mask_mem _ _).mpr ⟨j,?_⟩⟩
      change a i j = v at hi
      rw [hi]
      change 7*(k/7)+k%7=k
      omega
    · simpa only [decide_eq_false hk] using (collect_clean _ k (Nat.le_of_not_gt hk))

def inversions (r : Row) : ℕ := bits ((List.finRange 7).flatMap fun j =>
  ((List.finRange 7).filter fun i => decide (i < j ∧ ¬r i < r j)).map (address j))

theorem inversions_mem (r : Row) (k : ℕ) :
    (inversions r).testBit k = true ↔ ∃ j i, (i < j ∧ ¬r i < r j) ∧ address j i = k := by
  simp [inversions,bits_test,List.mem_flatMap]

theorem inversions_clean (r : Row) : Clean (inversions r) := by
  intro k hk
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,i,_,e⟩ := (inversions_mem _ _).mp h
  exact (not_lt_of_ge hk) (e ▸ address_lt j i)

theorem inversions_at (r : Row) (j i : X) :
    (inversions r).testBit (address j i) = decide (i<j ∧ ¬r i < r j) := by
  apply Bool.eq_iff_iff.mpr
  rw [inversions_mem,decide_eq_true_eq]
  exact ⟨fun ⟨j',i',hi,e⟩ => by obtain ⟨rfl,rfl⟩ := address_inj e; exact hi,
         fun hi => ⟨j,i,hi,rfl⟩⟩

theorem row_parity (r : Row) : negUnit (parity (inversions r)) = signRow r := by
  rw [parity_grid _ (inversions_clean _)]
  unfold gridSign signRow
  apply prod_congr rfl
  intro j _
  rw [show Iio j = univ.filter (fun i : X => i<j) from by ext i; simp,prod_filter]
  apply prod_congr rfl
  intro i _
  rw [inversions_at]
  by_cases h : i<j <;> by_cases q : r i < r j <;> simp [h,q,negUnit]

end MathPapers.Combinatorics.BKWLatinSevenCover
