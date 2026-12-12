import MathPapers.Combinatorics.BKWLatinSevenRows
import Mathlib.Data.List.FinRange

/-! Mask semantics and signed intersections of rows. A bit at 7j+v records
symbol v in column j. The parity accumulator covers 64 positions. -/
namespace MathPapers.Combinatorics.BKWLatinSevenMasks

open Finset BKWLatinSevenFiber BKWLatinSevenRows
open scoped BigOperators

def bits : List ℕ → ℕ
  | [] => 0
  | a :: l => (2^a) ||| bits l

theorem bits_test (l : List ℕ) (u : ℕ) : (bits l).testBit u = decide (u ∈ l) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp [bits, Nat.testBit_or,Nat.testBit_two_pow,ih,eq_comm]

def address (j v : X) : ℕ := 7*j.val + v.val

theorem address_inj {i j a b : X} (h : address i a = address j b) : i=j ∧ a=b := by
  unfold address at h
  have ha := a.isLt
  have hb := b.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem address_lt (j v : X) : address j v < 49 := by
  unfold address
  have hj := j.isLt
  have hv := v.isLt
  omega

def mask (r : Row) : ℕ := bits ((List.finRange 7).map fun j => address j (r j))

def above (r : Row) : ℕ := bits ((List.finRange 7).flatMap fun j =>
  ((List.finRange 7).filter fun v => decide (r j < v)).map (address j))

theorem mask_mem (r : Row) (u : ℕ) :
    (mask r).testBit u = true ↔ ∃ j, address j (r j) = u := by
  simp [mask,bits_test]

theorem above_mem (r : Row) (u : ℕ) :
    (above r).testBit u = true ↔ ∃ j v, r j < v ∧ address j v = u := by
  simp [above,bits_test,List.mem_flatMap]

theorem mask_at (r : Row) (j v : X) :
    (mask r).testBit (address j v) = decide (r j = v) := by
  apply Bool.eq_iff_iff.mpr
  rw [mask_mem,decide_eq_true_eq]
  exact ⟨fun ⟨i,h⟩ => by obtain ⟨h1,h2⟩ := address_inj h; simpa only [h1] using h2,
         fun h => ⟨j, by rw [h]⟩⟩

theorem above_at (r : Row) (j v : X) :
    (above r).testBit (address j v) = decide (r j < v) := by
  apply Bool.eq_iff_iff.mpr
  rw [above_mem,decide_eq_true_eq]
  exact ⟨fun ⟨i,w,hw,h⟩ => by obtain ⟨rfl,rfl⟩ := address_inj h; exact hw,
         fun h => ⟨j,v,h,rfl⟩⟩

theorem apart_mask (a b : Row) : Apart a b ↔ mask a &&& mask b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_imp]
    intro ha
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨i,hi⟩ := (mask_mem _ _).mp ha
    obtain ⟨j,hj⟩ := (mask_mem _ _).mp hb
    obtain ⟨rfl,eq⟩ := address_inj (hi.trans hj.symm)
    exact h i eq
  · intro h j hj
    have e := congrArg (fun n : ℕ => n.testBit (address j (a j))) h
    simp [Nat.testBit_and,mask_at,hj] at e

def negUnit (b : Bool) : ℤˣ := if b then -1 else 1

theorem negUnit_xor (b c : Bool) : negUnit (b ^^ c) = negUnit b * negUnit c := by
  cases b <;> cases c <;> decide

def mix : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => let y := mix k x
              y ^^^ (y >>> (2^k))

theorem mix_window (k x i : ℕ) : negUnit ((mix k x).testBit i) =
    ∏ j ∈ range (2^k), negUnit (x.testBit (i+j)) := by
  induction k generalizing i with
  | zero => simp [mix]
  | succ k ih =>
    rw [mix,Nat.testBit_xor,Nat.testBit_shiftRight,negUnit_xor,ih,ih,pow_succ,
      Nat.mul_two,prod_range_add]
    congr 1
    apply prod_congr rfl
    intro j _
    congr 2
    omega

def parity (x : ℕ) : Bool := (mix 6 x).testBit 0

def gridSign (x : ℕ) : ℤˣ := ∏ j : X, ∏ v : X, negUnit (x.testBit (address j v))

theorem grid_xor (x y : ℕ) : gridSign (x ^^^ y) = gridSign x * gridSign y := by
  simp only [gridSign,Nat.testBit_xor,negUnit_xor,prod_mul_distrib]

theorem pair_grid (a b : Row) (apart : Apart a b) :
    signPair a b = gridSign (mask a &&& above b) := by
  unfold signPair gridSign
  apply prod_congr rfl
  intro j _
  rw [prod_eq_single (a j)]
  · rw [Nat.testBit_and,mask_at,above_at]
    by_cases h : a j < b j
    · simp [h,not_lt_of_ge h.le,negUnit]
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (apart j))
      simp [h,h',negUnit]
  · intro v _ hv
    simp [Nat.testBit_and,mask_at, Ne.symm hv,negUnit]
  · simp

end MathPapers.Combinatorics.BKWLatinSevenMasks
