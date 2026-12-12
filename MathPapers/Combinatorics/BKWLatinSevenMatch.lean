import MathPapers.Combinatorics.BKWLatinSevenFactors

/-! Exact matching of the two outer row pairs and the middle row. -/
namespace MathPapers.Combinatorics.BKWLatinSevenMatch

open BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue BKWLatinSevenMasks
  BKWLatinSevenCover BKWLatinSevenXor BKWLatinSevenJoin BKWLatinSevenFactors

def packed (r : Row) : Term := rowTerm (List.ofFn r)

theorem packed_used (r : Row) : (packed r).used = mask r := by simp only [packed,rowTerm,read_ofFn]
theorem packed_greater (r : Row) : (packed r).greater = above r := by simp only [packed,rowTerm,read_ofFn]
theorem packed_sign (r : Row) : negUnit (packed r).neg =
    signRow r * interaction fixed (above r) := by
  rw [packed,rowTerm_sign,read_ofFn]

def Hit (a b m d e : Term) : Prop :=
  a.used &&& b.used = 0 ∧ d.used &&& e.used = 0 ∧
  (a.used ||| b.used) &&& m.used = 0 ∧
  d.used ||| e.used = available ^^^ m.used ^^^ (a.used ||| b.used)

instance hitDecidable (a b m d e : Term) : Decidable (Hit a b m d e) := by
  unfold Hit
  infer_instance

theorem xor_matrix (v : Choices) : xorRows (List.ofFn (decode (tail v))) =
    (fixed ^^^ (mask (tail v 0) ^^^ mask (tail v 1)) ^^^ mask (tail v 2)) ^^^
      (mask (tail v 3) ^^^ mask (tail v 4)) := by
  rw [fixed_xor]
  change mask id ^^^ (mask (fun j => j+1) ^^^ (mask (tail v 0) ^^^
    (mask (tail v 1) ^^^ (mask (tail v 2) ^^^ (mask (tail v 3) ^^^ (mask (tail v 4) ^^^ 0)))))) = _
  rw [Nat.xor_zero]
  ac_rfl

theorem xor_solve (u v f : ℕ) : u ^^^ v = f ↔ v = f ^^^ u := by
  constructor
  · rintro rfl
    rw [Nat.xor_comm (u ^^^ v) u,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rintro rfl
    rw [Nat.xor_comm f u,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem complete_xor (v : Choices) : Compatible v ↔
    xorRows (List.ofFn (decode (tail v))) = 2^49-1 := by
  rw [xor_iff]
  constructor
  · intro h j
    exact Finite.injective_iff_bijective.mp (col_injective v h j)
  · intro h i j ne c eq
    exact ne (Fin.succ_injective _ (Fin.succ_injective _
      ((h c).1 (a₁ := i.succ.succ) (a₂ := j.succ.succ) eq)))

theorem hit_iff (v : Choices) :
    Hit (packed (tail v 0)) (packed (tail v 1)) (packed (tail v 2))
      (packed (tail v 3)) (packed (tail v 4)) ↔ Compatible v := by
  simp only [Hit,packed_used]
  have equivalence : (mask (tail v 3) ^^^ mask (tail v 4) =
      available ^^^ mask (tail v 2) ^^^ (mask (tail v 0) ^^^ mask (tail v 1))) ↔
      Compatible v := by
    conv_rhs => rw [complete_xor,xor_matrix,xor_solve]
    have rem : available ^^^ mask (tail v 2) ^^^ (mask (tail v 0) ^^^ mask (tail v 1)) =
        (2^49-1) ^^^ (fixed ^^^ (mask (tail v 0) ^^^ mask (tail v 1)) ^^^ mask (tail v 2)) := by
      unfold available
      ac_rfl
    rw [rem]
  constructor
  · rintro ⟨ab,de,_,eq⟩
    rwa [or_eq_xor de,or_eq_xor ab,equivalence] at eq
  · intro h
    have group (i j : Fin 5) (hne : i ≠ j) : mask (tail v i) &&& mask (tail v j) = 0 :=
      (apart_mask _ _).mp (h i j hne)
    have ab := group 0 1 (by decide)
    have de := group 3 4 (by decide)
    refine ⟨ab,de,?_,?_⟩
    · rw [Nat.and_distrib_right,group 0 2 (by decide),group 1 2 (by decide),Nat.zero_or]
    · rwa [or_eq_xor de,or_eq_xor ab,equivalence]

end MathPapers.Combinatorics.BKWLatinSevenMatch
