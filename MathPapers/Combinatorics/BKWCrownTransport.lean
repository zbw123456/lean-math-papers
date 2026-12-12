import MathPapers.Combinatorics.BKWCrownExcess
import MathPapers.Combinatorics.BKWLatinSign

/-! Transporting all three coordinates by the same equivalence preserves
the diagonal, and conjugates each row and column permutation. -/
namespace MathPapers.Combinatorics.BKWCrownTransport

open BKWCrownDiagonal BKWCrownExcess BKWLatinBorder Equiv Finset
open scoped Classical

abbrev Idempotent (n : ℕ) := {a : BKWLatinBorder.Latin n // ∀ i, a.val i i = i}

variable {n : ℕ} [Fact (n+1).Prime]

noncomputable def transport (e : Fin (n+1) ≃ ZMod (n+1)) :
    Idempotent n ≃ Square (n+1) where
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

theorem transport_sign (e : Fin (n+1) ≃ ZMod (n+1)) (a : Idempotent n) :
    parity (transport e a) = BKWLatinSign.sign a.val := by
  have r (i : ZMod (n+1)) : row (transport e a) i = e.permCongr (rowPerm a.val (e.symm i)) :=
    Equiv.ext fun _ => rfl
  have c (j : ZMod (n+1)) : column (transport e a) j = e.permCongr (colPerm a.val (e.symm j)) :=
    Equiv.ext fun _ => rfl
  simp only [parity, BKWLatinSign.sign, r, c, Perm.sign_permCongr]
  exact congrArg₂ (· * ·) (Equiv.prod_comp e.symm (fun i => (rowPerm a.val i).sign))
    (Equiv.prod_comp e.symm (fun j => (colPerm a.val j).sign))

theorem signed_count (odd : 2 < n+1) :
    (∑ a : Idempotent n, (BKWLatinSign.sign a.val : ℤ)) ≠ 0 := by
  let e := Fintype.equivOfCardEq (α := Fin (n+1)) (β := ZMod (n+1)) (by simp)
  have h := excess_ne_zero odd
  rw [←(transport e).sum_comp (fun b => (parity b : ℤ))] at h
  simpa only [transport_sign] using h

end MathPapers.Combinatorics.BKWCrownTransport
