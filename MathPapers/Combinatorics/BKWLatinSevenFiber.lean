import MathPapers.Combinatorics.BKWLatinSign
import Mathlib.Algebra.BigOperators.Fin

/-! The seven-cycle fiber and its signed row-interaction formula. -/
namespace MathPapers.Combinatorics.BKWLatinSevenFiber

open BKWLatinBorder Equiv Finset
open scoped BigOperators

abbrev X := Fin 7
abbrev Row := X → X
abbrev Fiber := {r : Reduced 6 // ∀ j, r.val.val.val 1 j = j+1}

def signRow (a : Row) : ℤˣ :=
  ∏ j, ∏ i ∈ Iio j, if a i < a j then 1 else -1

def signPair (a b : Row) : ℤˣ :=
  ∏ j, if a j < b j then 1 else -1

def rowsWeight (a : X → Row) : ℤˣ :=
  (∏ i, signRow (a i)) * ∏ j, ∏ i ∈ Iio j, signPair (a i) (a j)

theorem weight_correct (a : Latin 6) : BKWLatinSign.sign a = rowsWeight a.val := by
  unfold BKWLatinSign.sign rowsWeight
  congr 1
  · exact prod_congr rfl fun i _ => (rowPerm a i).sign_eq_prod_prod_Iio
  · simp only [Equiv.Perm.sign_eq_prod_prod_Iio, signPair]
    change (∏ c : X, ∏ j : X, ∏ i ∈ Iio j, if a.val i c < a.val j c then (1:ℤˣ) else -1) = _
    rw [prod_comm]
    exact prod_congr rfl fun j _ => prod_comm

def decode (v : Fin 5 → Row) (i : X) : Row :=
  Fin.cases id (Fin.cases (fun j => j+1) v) i

def tailRows (a : X → Row) (i : Fin 5) : Row := a i.succ.succ

theorem tail_decode (v : Fin 5 → Row) : tailRows (decode v) = v := rfl

theorem decode_tail (a : Fiber) : decode (tailRows a.val.val.val.val) = a.val.val.val.val := by
  funext i j
  refine Fin.cases (a.val.val.property j).symm (fun i => ?_) i
  exact Fin.cases (a.property j).symm (fun _ => rfl) i

def Good (v : Fin 5 → Row) : Prop :=
  (∀ i, Function.Injective (decode v i)) ∧
  (∀ j, Function.Injective (fun i => decode v i j)) ∧
  ∀ i, decode v i 0 = i

instance goodDecidable (v : Fin 5 → Row) : Decidable (Good v) := by
  unfold Good Function.Injective
  infer_instance

def pack (a : Fiber) : {v : Fin 5 → Row // Good v} :=
  ⟨tailRows a.val.val.val.val, by
    unfold Good
    rw [decode_tail]
    exact ⟨fun i => (a.val.val.val.property.1 i).1,fun j => (a.val.val.val.property.2 j).1,a.val.property⟩⟩

def unpack (v : {a : Fin 5 → Row // Good a}) : Fiber :=
  ⟨⟨⟨⟨decode v.val, fun i => Finite.injective_iff_bijective.mp (v.property.1 i),
                  fun j => Finite.injective_iff_bijective.mp (v.property.2.1 j)⟩,
              fun _ => rfl⟩,v.property.2.2⟩,fun _ => rfl⟩

def fiberEquiv : Fiber ≃ {v : Fin 5 → Row // Good v} where
  toFun := pack
  invFun := unpack
  left_inv a := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact decode_tail a
  right_inv v := by
    apply Subtype.ext
    rfl

theorem sum_rows :
    (∑ a : Fiber, ((BKWLatinSign.sign a.val.val.val : ℤˣ) : ℤ)) =
    ∑ v : {a : Fin 5 → Row // Good a}, ((rowsWeight (decode v.val) : ℤˣ) : ℤ) := by
  classical
  rw [←fiberEquiv.sum_comp (fun v => ((rowsWeight (decode v.val) : ℤˣ) : ℤ))]
  apply sum_congr rfl
  intro a _
  change _ = ((rowsWeight (decode (tailRows a.val.val.val.val)) : ℤˣ) : ℤ)
  rw [decode_tail,weight_correct]

end MathPapers.Combinatorics.BKWLatinSevenFiber
