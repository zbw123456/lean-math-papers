import MathPapers.Combinatorics.BKWLatinSevenFiber

/-! Separate the five row permutations from the compatibility checks between them. -/
namespace MathPapers.Combinatorics.BKWLatinSevenRows

open BKWLatinSevenFiber Equiv Finset
open scoped BigOperators

def Apart (p q : Row) : Prop := ∀ j, p j ≠ q j

abbrev Choice (i : Fin 5) := {w : Perm X // w 0 = i.succ.succ ∧ Apart w id ∧ Apart w (fun j => j+1)}
abbrev Choices := (i : Fin 5) → Choice i

def tail (v : Choices) (i : Fin 5) : Row := v i |>.val

def Compatible (v : Choices) : Prop := ∀ i j, i ≠ j → Apart (tail v i) (tail v j)

instance apartDecidable (a b : Row) : Decidable (Apart a b) := by
  unfold Apart
  infer_instance

instance compatibleDecidable (a : Choices) : Decidable (Compatible a) := by
  unfold Compatible
  infer_instance

theorem diff_first (v : Fin 5 → Row) (h : Good v) (i : Fin 5) :
    Apart (v i) id ∧ Apart (v i) (fun j => j+1) := by
  constructor
  · intro j hij
    have eq := h.2.1 j (a₁ := i.succ.succ) (a₂ := 0) hij
    exact Fin.succ_ne_zero _ eq
  · intro j hij
    have eq := h.2.1 j (a₁ := i.succ.succ) (a₂ := 1) hij
    exact Fin.succ_ne_zero _ (Fin.succ_injective _ eq)

noncomputable def toChoices (v : {a : Fin 5 → Row // Good a}) :
    {a : Choices // Compatible a} :=
  ⟨fun i => ⟨Equiv.ofBijective (v.val i) (Finite.injective_iff_bijective.mp
      (v.property.1 i.succ.succ)), v.property.2.2 i.succ.succ, diff_first v.val v.property i⟩,
   fun i k h j eq => h (Fin.succ_injective _ (Fin.succ_injective _
      (v.property.2.1 j (a₁ := i.succ.succ) (a₂ := k.succ.succ) eq)))⟩

theorem zero_ne_rot (j : X) : j ≠ j+1 := by
  intro h
  have z : (0 : X) = 1 := add_left_cancel (show j+0=j+1 from (add_zero j).trans h)
  exact (by decide : (0 : X) ≠ 1) z

theorem injective_cons {n : ℕ} (a : X) (f : Fin n → X)
    (injective : Function.Injective f) (apart : ∀ i, a ≠ f i) :
    Function.Injective (Fin.cons a f) := by
  intro i j eq
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (apart j eq).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (apart i eq.symm).elim
    | succ j => exact congrArg Fin.succ (injective eq)

theorem col_injective (v : Choices) (h : Compatible v) (j : X) :
    Function.Injective (fun i => decode (tail v) i j) := by
  let f := fun i : Fin 5 => (v i).val j
  have E : (fun i => decode (tail v) i j) = Fin.cons j (Fin.cons (j+1) f) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  rw [E]
  apply injective_cons
  · apply injective_cons
    · intro i k eq
      by_contra ne
      exact h i k ne j eq
    · exact fun i e => (v i).property.2.2 j e.symm
  · exact Fin.cases (zero_ne_rot j) (fun i e => (v i).property.2.1 j e.symm)

def fromChoices (v : {a : Choices // Compatible a}) :
    {a : Fin 5 → Row // Good a} :=
  ⟨tail v.val, by
    refine ⟨fun i => ?_, col_injective v.val v.property,fun i => ?_⟩
    · refine Fin.cases (fun _ _ h => h) (fun i => ?_) i
      refine Fin.cases (fun _ _ h => add_right_cancel h) (fun i => (v.val i).val.injective) i
    · exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => (v.val i).property.1) i) i⟩

noncomputable def choicesEquiv : {a : Fin 5 → Row // Good a} ≃ {a : Choices // Compatible a} where
  toFun := toChoices
  invFun := fromChoices
  left_inv _ := Subtype.ext rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    exact Subtype.ext (Equiv.ext fun _ => rfl)

theorem sum_choices :
    (∑ a : Fiber, ((BKWLatinSign.sign a.val.val.val : ℤˣ) : ℤ)) =
    ∑ v : Choices, if Compatible v then ((rowsWeight (decode (tail v)) : ℤˣ) : ℤ) else 0 := by
  classical
  rw [sum_rows]
  rw [←Finset.sum_filter, Finset.sum_subtype (p := Compatible) _ (fun _ => by simp)]
  rw [←choicesEquiv.sum_comp (fun v => ((rowsWeight (decode (tail v.val)) : ℤˣ) : ℤ))]
  rfl

end MathPapers.Combinatorics.BKWLatinSevenRows
