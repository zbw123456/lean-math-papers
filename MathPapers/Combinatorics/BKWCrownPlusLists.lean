import MathPapers.Combinatorics.BKWCrownPlusBijection
import MathPapers.Combinatorics.BKWCrownGeneralLists

/-! Simultaneous transport of the two indices and the symbols, followed by
the integer coefficient criterion for independent lists. -/
namespace MathPapers.Combinatorics.BKWCrownPlusLists

open Equiv Finset BKWLatinBorder BKWCrownPlusAction BKWCrownGeneralCoefficient
  BKWCrownGeneralGraph BKWSectionSevenQuestions BKWSevenChoice
open BKWCrownTransport (Idempotent)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

noncomputable def transport (e : Fin (p+1) ≃ Point p) :
    Idempotent p ≃ Square p where
  toFun a := ⟨fun i j => e (a.val.val (e.symm i) (e.symm j)),
    fun i => e.bijective.comp ((a.val.property.1 _).comp e.symm.bijective),
    fun j => e.bijective.comp ((a.val.property.2 _).comp e.symm.bijective),
    fun i => by simp [a.property]⟩
  invFun b := ⟨⟨fun i j => e.symm (b.val (e i) (e j)),
    fun i => e.symm.bijective.comp ((b.property.1 _).comp e.bijective),
    fun j => e.symm.bijective.comp ((b.property.2.1 _).comp e.bijective)⟩,
    fun i => by simp [b.property.2.2]⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    simp
  right_inv b := by
    apply Subtype.ext
    funext i j
    simp

theorem transport_sign (e : Fin (p+1) ≃ Point p) (a : Idempotent p) :
    parity (transport e a) = BKWLatinSign.sign a.val := by
  have r (i : Point p) : row (transport e a) i = e.permCongr (rowPerm a.val (e.symm i)) :=
    Equiv.ext fun _ => rfl
  have c (j : Point p) : col (transport e a) j = e.permCongr (colPerm a.val (e.symm j)) :=
    Equiv.ext fun _ => rfl
  simp only [parity, BKWLatinSign.sign, r, c, Perm.sign_permCongr]
  exact congrArg₂ (· * ·) (Equiv.prod_comp e.symm (fun i => (rowPerm a.val i).sign))
    (Equiv.prod_comp e.symm (fun j => (colPerm a.val j).sign))

noncomputable def labels (q : ℕ) [Fact q.Prime] : Fin (q+1) ≃ Point q :=
  Fintype.equivOfCardEq (by simp [Point])

theorem residue (odd : 2 < p) :
    (excess p : ZMod p) =
      -(∑ u : BKWCrownFunction.Complete p, ((BKWCrownFixed.weight u : ℤ) : ZMod p)) := by
  rw [←BKWCrownPlusBijection.weighted odd,
    ←(transport (labels p)).sum_comp (fun b => ((parity b : ℤ) : ZMod p))]
  simp only [transport_sign,excess,Int.cast_sum]

theorem signed_mod (odd : 2 < p) : (excess p : ZMod p) ≠ 0 := by
  rw [residue odd]
  exact neg_ne_zero.mpr (BKWCrownFixed.complete_nonzero odd)

theorem signed_count (odd : 2 < p) : excess p ≠ 0 := by
  intro h
  apply signed_mod odd
  rw [h,Int.cast_zero]

theorem lists (odd : 2 < p) : mixedChoosable (graph p) (p+1) (p+1) :=
  BKWCrownGeneralLists.lists_of_excess (signed_count odd)

theorem list_number (odd : 2 < p) :
    IsLeast {k | totalChoosable (graph p) k} (p+1) :=
  BKWCrownGeneralLists.sharp_of_lists (lists odd) (by omega)

theorem conjecture_C (odd : 2 < p) : mixedChoosable (graph p)
    (BKWShannon.maxDegree (graph p)+2) (BKWShannon.maxDegree (graph p)+1) := by
  rw [maximum]
  intro V E hv he
  exact lists odd V E (fun i => (Nat.le_succ _).trans (hv i)) he

theorem six : IsLeast {k | totalChoosable (graph 5) k} 6 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact list_number (p := 5) (by decide)

theorem eight : IsLeast {k | totalChoosable (graph 7) k} 8 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact list_number (p := 7) (by decide)

end MathPapers.Combinatorics.BKWCrownPlusLists
