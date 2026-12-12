import MathPapers.Combinatorics.BKWLatinSevenJoin
import MathPapers.Combinatorics.BKWLatinSevenXor

/-! Exact seven-row sign expansion and bilinearity of inversion contributions. -/
namespace MathPapers.Combinatorics.BKWLatinSevenFactors

open Finset BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue BKWLatinSevenMasks
  BKWLatinSevenCover BKWLatinSevenXor BKWLatinSevenJoin
open scoped BigOperators

theorem prod_seven {α : Type} [CommMonoid α] (f : X → α) :
    (∏ i : X, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * f 6))))) = _
  ac_rfl

theorem triangular {α : Type} [CommMonoid α] (f : X → X → α) :
    (∏ j, ∏ i ∈ Iio j, f i j) = f 0 1 * f 0 2 * f 1 2 * f 0 3 * f 1 3 * f 2 3 * f 0 4 * f 1 4 * f 2 4 * f 3 4 * f 0 5 * f 1 5 * f 2 5 * f 3 5 * f 4 5 * f 0 6 * f 1 6 * f 2 6 * f 3 6 * f 4 6 * f 5 6 := by
  rw [prod_seven]
  rw [show Iio (0 : X) = ∅ from by decide]
  rw [show Iio (1 : X) = {0} from by decide]
  rw [show Iio (2 : X) = {0,1} from by decide]
  rw [show Iio (3 : X) = {0,1,2} from by decide]
  rw [show Iio (4 : X) = {0,1,2,3} from by decide]
  rw [show Iio (5 : X) = {0,1,2,3,4} from by decide]
  rw [show Iio (6 : X) = {0,1,2,3,4,5} from by decide]
  simp only [Finset.prod_empty,
    Finset.prod_singleton,
    Finset.prod_insert (show (0 : X) ∉ {1} from by decide),
    Finset.prod_insert (show (0 : X) ∉ {1,2} from by decide),
    Finset.prod_insert (show (1 : X) ∉ {2} from by decide),
    Finset.prod_insert (show (0 : X) ∉ {1,2,3} from by decide),
    Finset.prod_insert (show (1 : X) ∉ {2,3} from by decide),
    Finset.prod_insert (show (2 : X) ∉ {3} from by decide),
    Finset.prod_insert (show (0 : X) ∉ {1,2,3,4} from by decide),
    Finset.prod_insert (show (1 : X) ∉ {2,3,4} from by decide),
    Finset.prod_insert (show (2 : X) ∉ {3,4} from by decide),
    Finset.prod_insert (show (3 : X) ∉ {4} from by decide),
    Finset.prod_insert (show (0 : X) ∉ {1,2,3,4,5} from by decide),
    Finset.prod_insert (show (1 : X) ∉ {2,3,4,5} from by decide),
    Finset.prod_insert (show (2 : X) ∉ {3,4,5} from by decide),
    Finset.prod_insert (show (3 : X) ∉ {4,5} from by decide),
    Finset.prod_insert (show (4 : X) ∉ {5} from by decide)]
  simp only [one_mul,mul_one]
  ac_rfl

def interaction (x y : ℕ) : ℤˣ := gridSign (x &&& y)

theorem interaction_left (x y z : ℕ) :
    interaction (x ^^^ y) z = interaction x z * interaction y z := by
  rw [interaction,Nat.and_xor_distrib_right,grid_xor]
  rfl

theorem interaction_right (x y z : ℕ) :
    interaction x (y ^^^ z) = interaction x y * interaction x z := by
  rw [interaction,Nat.and_xor_distrib_left,grid_xor]
  rfl

theorem sign_interaction (a b : Row) (h : Apart a b) :
    signPair a b = interaction (mask a) (above b) := pair_grid _ _ h

theorem fixed_apart : Apart (id : Row) (fun j => j+1) := zero_ne_rot

theorem fixed_xor : fixed = mask id ^^^ mask (fun j => j+1) :=
  or_eq_xor ((apart_mask _ _).mp fixed_apart)

theorem fixed_clean : Clean fixed := clean_or (clean_mask _) (clean_mask _)

theorem available_clean : Clean available := by
  apply clean_xor _ fixed_clean
  intro k hk
  rw [Nat.testBit_two_pow_sub_one,decide_eq_false (Nat.not_lt_of_ge hk)]

theorem rowTerm_sign (w : List X) : negUnit (rowTerm w).neg =
    signRow (readRow w) * interaction fixed (above (readRow w)) := by
  rw [rowTerm,negUnit_xor,row_parity,parity_grid _ (clean_and fixed_clean)]
  rfl

theorem pairTerm_sign (a b : Term) (ca : Clean a.used) :
    negUnit (pairTerm a b).neg = negUnit a.neg * negUnit b.neg * interaction a.used b.greater := by
  simp only [pairTerm,negUnit_xor,parity_grid _ (clean_and ca),interaction]

theorem end_sign (q : Term) (cq : Clean q.used) :
    negUnit (lateSign q) = negUnit q.neg * interaction (available ^^^ q.used) q.greater := by
  rw [lateSign,negUnit_xor,parity_grid _ (clean_and (clean_xor available_clean cq))]
  rfl

theorem all_apart (v : Choices) (h : Compatible v) (i j : X) (ne : i ≠ j) :
    Apart (decode (tail v) i) (decode (tail v) j) :=
  fun c e => ne (col_injective v h c e)

end MathPapers.Combinatorics.BKWLatinSevenFactors
