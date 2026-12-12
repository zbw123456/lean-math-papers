import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic

/-! Weighted sums invariant under cyclic translation in prime order reduce
modulo that prime to the constant binary words. -/
namespace MathPapers.Combinatorics.BKWPrimeOrbit

open Finset MulAction
open scoped BigOperators

abbrev Word (n : ℕ) := Fin (n+1) → Bool

def move {n : ℕ} (k : Fin (n+1)) (b : Word n) : Word n := fun i => b (i-k)

def fiberAction {n : ℕ} (H : Word n → ZMod (n+1)) (stable : ∀ k b, H (move k b) = H b) (c : ZMod (n+1)) :
    MulAction (Multiplicative (Fin (n+1))) {b // H b = c} where
  smul a b := ⟨move a.toAdd b.val, (stable _ _).trans b.property⟩
  one_smul b := by apply Subtype.ext; funext i; exact congrArg b.val (sub_zero i)
  mul_smul a b w := by
    apply Subtype.ext; funext i; apply congrArg w.val
    change i - (a.toAdd+b.toAdd) = i-a.toAdd-b.toAdd
    abel

theorem fiber_count {n : ℕ} [Fact (n+1).Prime] (H : Word n → ZMod (n+1))
    (stable : ∀ k b, H (move k b) = H b) (c : ZMod (n+1)) :
    (Nat.card {b // H b = c} : ZMod (n+1)) = Nat.card {v : Bool // H (fun _ => v) = c} := by
  let G := Multiplicative (Fin (n+1))
  let A := {b // H b = c}
  letI : MulAction G A := fiberAction H stable c
  have group : IsPGroup (n+1) G := IsPGroup.of_card (n := 1) (by simp [G,Nat.card_eq_fintype_card])
  have fixed (v : fixedPoints G A) : (fun _ : Fin (n+1) => v.val.val 0) = v.val.val := by
    funext i
    have h := mem_fixedPoints.mp v.property (Multiplicative.ofAdd i)
    have eq := congrArg (fun w : A => w.val i) h
    change v.val.val (i-i) = v.val.val i at eq
    simpa using eq
  let e : fixedPoints G A ≃ {v : Bool // H (fun _ => v) = c} :=
    { toFun := fun v => ⟨v.val.val 0, (congrArg H (fixed v)).trans v.val.property⟩
      invFun := fun v => ⟨⟨fun _ => v.val,v.property⟩,fun _ => rfl⟩
      left_inv := fun v => Subtype.ext (Subtype.ext (fixed v))
      right_inv := fun _ => rfl }
  rw [←Nat.card_congr e]
  exact (ZMod.eq_iff_modEq_nat _).mpr (group.card_modEq_card_fixedPoints A)

theorem by_value {n : ℕ} {S : Type*} [Fintype S] (f : S → ZMod (n+1)) :
    (∑ x, f x) = ∑ c, (Nat.card {x // f x = c} : ZMod (n+1)) * c := by
  classical
  rw [←Fintype.sum_fiberwise f (fun x => f x)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _x : {x // f x = c}, c := sum_congr rfl fun x _ => x.property
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem sum_cyclic {n : ℕ} [Fact (n+1).Prime] (H : Word n → ZMod (n+1))
    (stable : ∀ k b, H (move k b) = H b) :
    (∑ b, H b) = H (fun _ => false) + H (fun _ => true) := by
  rw [by_value H]
  simp only [fiber_count H stable]
  rw [←by_value (fun v : Bool => H (fun _ => v))]
  simp [add_comm]

end MathPapers.Combinatorics.BKWPrimeOrbit
