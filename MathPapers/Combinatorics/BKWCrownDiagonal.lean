import MathPapers.Combinatorics.BKWCrownFixed

/-! Simultaneous translation of row, column and symbol preserves the
idempotent diagonal. Fixed squares are determined by their zeroth row. -/
namespace MathPapers.Combinatorics.BKWCrownDiagonal

open BKWCrownOrbit BKWCrownFunction BKWCrownFixed MulAction Equiv Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev Square (p : ℕ) [Fact p.Prime] :=
  {a : ZMod p → ZMod p → ZMod p // (∀ i, Function.Bijective (a i)) ∧
    (∀ j, Function.Bijective (fun i => a i j)) ∧ ∀ i, a i i = i}

def move (s : ZMod p) (a : Square p) : Square p :=
  ⟨fun i j => a.val (i+s) (j+s) - s,
   fun i => (Equiv.subRight s).bijective.comp ((a.property.1 (i+s)).comp (Equiv.addRight s).bijective),
   fun j => (Equiv.subRight s).bijective.comp ((a.property.2.1 (j+s)).comp (Equiv.addRight s).bijective),
   fun i => by simp [a.property.2.2]⟩

instance action : MulAction (Translations p) (Square p) where
  smul s a := move s.toAdd a
  one_smul a := by
    apply Subtype.ext
    funext i j
    change a.val (i+0) (j+0) - 0 = _
    simp
  mul_smul s t a := by
    apply Subtype.ext
    funext i j
    change a.val (i+(s.toAdd+t.toAdd)) (j+(s.toAdd+t.toAdd)) - (s.toAdd+t.toAdd) =
      a.val (i+s.toAdd+t.toAdd) (j+s.toAdd+t.toAdd) - t.toAdd - s.toAdd
    rw [add_assoc i, add_assoc j, sub_sub, add_comm t.toAdd s.toAdd]

abbrev Invariant (p : ℕ) [Fact p.Prime] := ↥(fixedPoints (Translations p) (Square p))

theorem formula (a : Invariant p) (i j : ZMod p) : a.val.val i j = i + a.val.val 0 (j-i) := by
  have h := congrArg (fun b : Square p => b.val 0 (j-i)) (a.property (Multiplicative.ofAdd i))
  change a.val.val (0+i) (j-i+i) - i = _ at h
  rw [zero_add, sub_add_cancel] at h
  exact sub_eq_iff_eq_add'.mp h

def extract (a : Invariant p) : Complete p := by
  refine ⟨a.val.val 0, a.val.property.2.2 0, a.val.property.1 0, ?_⟩
  have eq : (fun x => x - a.val.val 0 x) = fun x => -a.val.val (-x) 0 := by
    funext x
    rw [formula a (-x) 0, zero_sub, neg_neg, neg_add, neg_neg, sub_eq_add_neg]
  rw [eq]
  exact (Equiv.neg _).bijective.comp ((a.val.property.2.1 0).comp (Equiv.neg _).bijective)

def extend (f : Complete p) : Square p := by
  refine ⟨fun i j => i + f.val (j-i), fun i =>
    (Equiv.addLeft i).bijective.comp (f.property.2.1.comp (Equiv.subRight i).bijective), ?_,
    fun i => by simp [f.property.1]⟩
  intro j
  have eq : (fun i => i + f.val (j-i)) = fun i => j - ((j-i) - f.val (j-i)) := by
    funext i
    abel
  rw [eq]
  exact (Equiv.subLeft j).bijective.comp (f.property.2.2.comp (Equiv.subLeft j).bijective)

theorem extend_fixed (f : Complete p) : extend f ∈ fixedPoints (Translations p) (Square p) := by
  intro s
  apply Subtype.ext
  funext i j
  change i+s.toAdd + f.val (j+s.toAdd-(i+s.toAdd)) - s.toAdd = i + f.val (j-i)
  rw [add_sub_add_right_eq_sub]
  abel

def correspondence (p : ℕ) [Fact p.Prime] : Invariant p ≃ Complete p where
  toFun := extract
  invFun f := ⟨extend f, extend_fixed f⟩
  left_inv a := Subtype.ext (Subtype.ext (funext fun i => funext fun j => (formula a i j).symm))
  right_inv f := by
    apply Subtype.ext
    funext j
    change 0 + f.val (j-0) = f.val j
    simp

end MathPapers.Combinatorics.BKWCrownDiagonal
