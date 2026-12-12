import MathPapers.Combinatorics.BKWLatinSevenMatch

/-! Identify the sign tallied by the sparse join on every completed Latin square. -/
namespace MathPapers.Combinatorics.BKWLatinSevenWeight

open BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue BKWLatinSevenMasks
  BKWLatinSevenCover BKWLatinSevenXor BKWLatinSevenJoin BKWLatinSevenFactors BKWLatinSevenMatch
open scoped BigOperators

def joined (a b m d e : Term) : Bool :=
  let u := pairTerm a b
  true ^^ m.neg ^^ u.neg ^^ parity (u.used &&& m.greater) ^^ lateSign (pairTerm d e)

theorem fixed_sign : negUnit true = signRow id * signRow (fun j => j+1) * signPair id (fun j => j+1) := by
  decide

theorem parity_as_interaction {u g : ℕ} (h : Clean u) : negUnit (parity (u &&& g)) = interaction u g :=
  parity_grid _ (clean_and h)

theorem joined_weight (v : Choices) (legal : Compatible v) :
    negUnit (joined (packed (tail v 0)) (packed (tail v 1)) (packed (tail v 2))
       (packed (tail v 3)) (packed (tail v 4))) = rowsWeight (decode (tail v)) := by
  have legalHit := (hit_iff v).mpr legal
  simp only [Hit,packed_used] at legalHit
  obtain ⟨ab,de,_,key⟩ := legalHit
  have rem : available ^^^ (mask (tail v 3) ||| mask (tail v 4)) =
      (mask (tail v 0) ^^^ mask (tail v 1)) ^^^ mask (tail v 2) := by
    rw [key,or_eq_xor ab]
    calc
      _ = (available ^^^ available) ^^^ ((mask (tail v 0) ^^^ mask (tail v 1)) ^^^ mask (tail v 2)) := by ac_rfl
      _ = _ := by rw [Nat.xor_self,Nat.zero_xor]
  have cleanR (r : Row) : Clean (packed r).used := packed_used r ▸ clean_mask r
  have cleanP (r s : Row) : Clean (pairTerm (packed r) (packed s)).used :=
    clean_or (cleanR r) (cleanR s)
  simp only [joined,negUnit_xor,parity_as_interaction (cleanP _ _),end_sign _ (cleanP _ _),
    pairTerm_sign _ _ (cleanR _),packed_sign]
  simp only [pairTerm,packed_used,packed_greater]
  rw [rem]
  simp only [or_eq_xor ab,or_eq_xor de,fixed_xor,interaction_left,interaction_right]
  rw [fixed_sign,rowsWeight,prod_seven,triangular]
  rw [sign_interaction _ _ (all_apart v legal 0 2 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 1 2 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 0 3 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 1 3 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 2 3 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 0 4 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 1 4 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 2 4 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 3 4 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 0 5 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 1 5 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 2 5 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 3 5 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 4 5 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 0 6 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 1 6 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 2 6 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 3 6 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 4 6 (by decide))]
  rw [sign_interaction _ _ (all_apart v legal 5 6 (by decide))]
  simp only [show decode (tail v) 0 = id from rfl,
    show decode (tail v) 1 = (fun j => j+1) from rfl,
    show decode (tail v) 2 = tail v 0 from rfl,
    show decode (tail v) 3 = tail v 1 from rfl,
    show decode (tail v) 4 = tail v 2 from rfl,
    show decode (tail v) 5 = tail v 3 from rfl,
    show decode (tail v) 6 = tail v 4 from rfl]
  ac_rfl

end MathPapers.Combinatorics.BKWLatinSevenWeight
