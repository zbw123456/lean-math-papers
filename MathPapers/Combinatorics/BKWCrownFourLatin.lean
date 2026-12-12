import MathPapers.Combinatorics.BKWCrownTransport

/-! Classify the two order-four idempotent squares by fixing the entry (0,1).
A trial entry must leave a different admissible value in each other column. -/
namespace MathPapers.Combinatorics.BKWCrownFourLatin

open BKWCrownTransport BKWLatinBorder

def table : Bool → Fin 4 → Fin 4 → Fin 4
  | false => ![![0,2,3,1],![3,1,0,2],![1,3,2,0],![2,0,1,3]]
  | true => ![![0,3,1,2],![2,1,3,0],![3,0,2,1],![1,2,0,3]]

theorem inverse : ∀ (b : Bool) (i j : Fin 4), table b i (table b j i) = j ∧
    table b (table b i j) i = j := by decide

def model (b : Bool) : Idempotent 3 :=
  ⟨⟨table b, fun i => Function.bijective_iff_has_inverse.mpr
      ⟨fun j => table b j i,fun j => (inverse b i j).2,fun j => (inverse b i j).1⟩,
      fun i => Function.bijective_iff_has_inverse.mpr
      ⟨table b i,fun j => (inverse b i j).1,fun j => (inverse b i j).2⟩⟩,
    (show ∀ (c : Bool) (i : Fin 4), table c i i = i by decide) b⟩

def Possible (b : Bool) (i j x : Fin 4) : Prop :=
  (i=j ↔ x=i) ∧ (i=j ↔ x=j) ∧
    (if i=0 then (j=1 ↔ x=table b 0 1) else x ≠ table b 0 j)

instance possibleDecidable (b : Bool) (i j x : Fin 4) : Decidable (Possible b i j x) := by
  unfold Possible
  infer_instance

def Viable (b : Bool) (i j x : Fin 4) : Prop :=
  Possible b i j x ∧ ∀ k : Fin 4, k ≠ j → ∃ y : Fin 4, Possible b i k y ∧ y ≠ x

instance viableDecidable (b : Bool) (i j x : Fin 4) : Decidable (Viable b i j x) := by
  unfold Viable
  infer_instance

set_option maxHeartbeats 1500000 in
theorem forced : ∀ (b : Bool) (i j x : Fin 4), Viable b i j x →
    (∀ k : Fin 4, k ≠ j → ∃ y : Fin 4, Viable b i k y ∧ y ≠ x) →
    x = table b i j := by decide

theorem admissible (a : Idempotent 3) (b : Bool)
    (key : a.val.val 0 1 = table b 0 1) (i j : Fin 4)
    (earlier : i ≠ 0 → a.val.val 0 j = table b 0 j) :
    Possible b i j (a.val.val i j) := by
  refine ⟨⟨fun h => h ▸ a.property j,fun h => (a.val.property.1 i).1 ((a.property i).trans h.symm)⟩,
    ⟨fun h => h ▸ a.property j,fun h => (a.val.property.2 j).1 (h.trans (a.property j).symm)⟩,?_⟩
  split_ifs with h
  · subst i
    rw [←key]
    exact (a.val.property.1 0).1.eq_iff.symm
  · rw [←earlier h]
    exact (a.val.property.2 j).1.ne h

theorem row (a : Idempotent 3) (b : Bool) (key : a.val.val 0 1 = table b 0 1)
    (i : Fin 4) (prev : i ≠ 0 → ∀ j, a.val.val 0 j = table b 0 j) :
    ∀ j, a.val.val i j = table b i j := by
  have ok (j) := admissible a b key i j (fun h => prev h j)
  have v (j) : Viable b i j (a.val.val i j) :=
    ⟨ok j,fun k h => ⟨a.val.val i k,ok k,(a.val.property.1 i).1.ne h⟩⟩
  exact fun j => forced b i j _ (v j) fun k h =>
    ⟨a.val.val i k,v k,(a.val.property.1 i).1.ne h⟩

theorem key_choice (a : Idempotent 3) : ∃ b : Bool, a.val.val 0 1 = table b 0 1 := by
  have ne0 : a.val.val 0 1 ≠ 0 := fun h =>
    (by decide : (1 : Fin 4) ≠ 0) ((a.val.property.1 0).1 (h.trans (a.property 0).symm))
  have ne1 : a.val.val 0 1 ≠ 1 := fun h =>
    (by decide : (0 : Fin 4) ≠ 1) ((a.val.property.2 1).1 (h.trans (a.property 1).symm))
  exact (show ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → ∃ b : Bool, x = table b 0 1 by decide) _ ne0 ne1

theorem classify (a : Idempotent 3) : ∃ b : Bool, a = model b := by
  obtain ⟨b,hb⟩ := key_choice a
  have zero := row a b hb 0 (fun h => (h rfl).elim)
  refine ⟨b,Subtype.ext (Subtype.ext ?_)⟩
  funext i j
  exact row a b hb i (fun _ => zero) j

theorem distinct : Function.Injective model := by
  intro b c h
  have eq : table b 0 1 = table c 0 1 := congrArg (fun a : Idempotent 3 => a.val.val 0 1) h
  exact (show ∀ b c : Bool, table b 0 1 = table c 0 1 → b=c by decide) _ _ eq

noncomputable def models : Bool ≃ Idempotent 3 :=
  Equiv.ofBijective model ⟨distinct,fun a => (classify a).imp fun _ h => h.symm⟩

theorem card : Fintype.card (Idempotent 3) = 2 := by
  rw [← Fintype.card_congr models]
  decide

theorem positive (b : Bool) : BKWLatinSign.sign (model b).val = 1 := by
  have eq (i : Fin 4) : colPerm (model b).val i = (rowPerm (model b).val i).symm := by
    apply Equiv.ext
    intro j
    exact (Equiv.eq_symm_apply _).mpr (inverse b i j).1
  unfold BKWLatinSign.sign
  simp only [eq,Equiv.Perm.sign_symm,Int.units_mul_self]

theorem signed_sum : (∑ a : Idempotent 3, (BKWLatinSign.sign a.val : ℤ)) = 2 := by
  rw [←models.sum_comp (fun a => (BKWLatinSign.sign a.val : ℤ))]
  change (∑ b : Bool, (BKWLatinSign.sign (model b).val : ℤ)) = _
  simp [positive]

end MathPapers.Combinatorics.BKWCrownFourLatin
