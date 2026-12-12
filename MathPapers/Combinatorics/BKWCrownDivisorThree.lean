import MathPapers.Combinatorics.BKWCrownGeneralCoefficient
import MathPapers.Combinatorics.BKWCrownExact

/-! Order three has a unique, symmetric idempotent Latin square. -/
namespace MathPapers.Combinatorics.BKWCrownDivisorThree

open Finset BKWCrownTransport BKWLatinBorder BKWCrownGeneralCoefficient
  BKWCrownGeneralPolynomial

def table : Fin 3 → Fin 3 → Fin 3 := ![![0,2,1],![2,1,0],![1,0,2]]

theorem symmetry : ∀ i j, table i j = table j i := by decide

theorem inverse : ∀ i j, table i (table i j) = j := by decide

def model : Idempotent 2 := by
  have row (i) : Function.Bijective (table i) :=
    Function.bijective_iff_has_inverse.mpr ⟨table i,inverse i,inverse i⟩
  refine ⟨⟨table,row,fun j => ?_⟩,(show ∀ i, table i i = i by decide)⟩
  rw [show (fun i => table i j) = table j from funext fun i => symmetry i j]
  exact row j

theorem unique (a : Idempotent 2) : a = model := by
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  by_cases eq : i = j
  · subst j
    exact (a.property i).trans (model.property i).symm
  have hi : a.val.val i j ≠ i := fun h =>
    eq ((a.val.property.1 i).1 ((a.property i).trans h.symm))
  have hj : a.val.val i j ≠ j := fun h =>
    eq ((a.val.property.2 j).1 (h.trans (a.property j).symm))
  exact (show ∀ x y z, x ≠ y → z ≠ x → z ≠ y → z = table x y by decide) i j _ eq hi hj

theorem positive : BKWLatinSign.sign model.val = 1 := by
  have eq (i) : colPerm model.val i = rowPerm model.val i := Equiv.ext fun j => symmetry j i
  simp only [BKWLatinSign.sign, eq,Int.units_mul_self]

theorem signed_sum : excess 2 = 1 := by
  have eq : (univ : Finset (Idempotent 2)) = {model} := by
    ext a
    simp [unique a]
  rw [excess,eq,sum_singleton,positive]
  rfl

theorem coefficient : (poly 2).coeff (target 2) = -6 := by
  rw [BKWCrownExact.exact_coefficient,signed_sum]
  decide

end MathPapers.Combinatorics.BKWCrownDivisorThree
