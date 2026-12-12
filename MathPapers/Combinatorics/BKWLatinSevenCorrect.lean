import MathPapers.Combinatorics.BKWLatinSevenJoinSum
import MathPapers.Combinatorics.BKWLatinSevenSum

/-! The two counters of the executable join count the actual signs in the fixed fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCorrect

open Finset BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue BKWLatinSevenMasks
  BKWLatinSevenJoin BKWLatinSevenMatch BKWLatinSevenWeight BKWLatinSevenJoinSum BKWLatinSevenSum
open scoped BigOperators

theorem total_terms {α : Type} [AddCommMonoid α] (i : Fin 5) (g : Term → α) :
    total (rowTerms i) g = ∑ w : Choice i, g (packed w.val) := by
  rw [rowTerms,total_map]
  exact (sum_catalogue i (fun x => g (rowTerm x))).symm

theorem total_five :
    counts = ∑ m : Choice 2, ∑ a : Choice 0, ∑ b : Choice 1, ∑ d : Choice 3, ∑ e : Choice 4,
      contribution (packed a.val) (packed b.val) (packed m.val) (packed d.val) (packed e.val) := by
  rw [counts_expanded]
  simp only [total_terms]

theorem move_middle {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid δ]
    (f : α → β → γ → δ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem contribution_sum :
    (∑ v : Choices, contribution (packed (tail v 0)) (packed (tail v 1)) (packed (tail v 2))
          (packed (tail v 3)) (packed (tail v 4))) = counts := by
  rw [sum_five,total_five]
  exact move_middle _

def unitTally (u : ℤˣ) : Tally := singleton (decide (u = -1))

theorem unitTally_negUnit (b : Bool) : unitTally (negUnit b) = singleton b := by
  cases b <;> decide

theorem contribution_score (v : Choices) :
    contribution (packed (tail v 0)) (packed (tail v 1)) (packed (tail v 2))
        (packed (tail v 3)) (packed (tail v 4)) =
    if Compatible v then unitTally (rowsWeight (decode (tail v))) else 0 := by
  unfold contribution
  simp only [hit_iff]
  split_ifs with h
  · rw [←joined_weight v h,unitTally_negUnit]
  · rfl

theorem score_transform {α : Type} [AddCommMonoid α] (f : ℤˣ → α) :
    (∑ a : Fiber, f (BKWLatinSign.sign a.val.val.val)) =
    ∑ v : Choices, if Compatible v then f (rowsWeight (decode (tail v))) else 0 := by
  classical
  rw [←Finset.sum_filter, Finset.sum_subtype (p := Compatible) _ (fun _ => by simp)]
  rw [←(fiberEquiv.trans choicesEquiv).sum_comp (fun v => f (rowsWeight (decode (tail v.val))))]
  apply sum_congr rfl
  intro a _
  change _ = f (rowsWeight (decode (tailRows a.val.val.val.val)))
  rw [decode_tail,weight_correct]

theorem fiber_tally : (∑ a : Fiber, unitTally (BKWLatinSign.sign a.val.val.val)) = counts := by
  rw [score_transform,←contribution_sum]
  exact sum_congr rfl fun v _ => (contribution_score v).symm

def difference : Tally →+ ℤ where
  toFun := balance
  map_zero' := rfl
  map_add' x y := by simp [balance]; omega

theorem unitTally_value (u : ℤˣ) : difference (unitTally u) = (u : ℤ) := by
  obtain h | h := Int.units_eq_one_or u <;> rw [h] <;> decide

theorem signed_correct : (∑ a : Fiber, ((BKWLatinSign.sign a.val.val.val : ℤˣ) : ℤ)) = balance counts := by
  change _ = difference counts
  rw [←fiber_tally,map_sum]
  exact sum_congr rfl fun a _ => (unitTally_value _).symm

def population : Tally →+ ℕ where
  toFun t := t.1 + t.2
  map_zero' := rfl
  map_add' x y := by simp; omega

theorem unitTally_population (u : ℤˣ) : population (unitTally u) = 1 := by
  obtain h | h := Int.units_eq_one_or u <;> rw [h] <;> decide

theorem unitTally_positive (u : ℤˣ) : (unitTally u).1 = if u = 1 then 1 else 0 := by
  obtain h | h := Int.units_eq_one_or u <;> rw [h] <;> decide

theorem unitTally_negative (u : ℤˣ) : (unitTally u).2 = if u = -1 then 1 else 0 := by
  obtain h | h := Int.units_eq_one_or u <;> rw [h] <;> decide

theorem indicator_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a, if p a then (1:ℕ) else 0) = Fintype.card {a // p a} := by
  classical
  rw [←Finset.sum_filter,Finset.sum_subtype (F := inferInstanceAs (Fintype (Subtype p))) (p := p) _ (fun _ => by simp)]
  simp

theorem population_sum {α : Type} [Fintype α] (f : α → ℤˣ) :
    Fintype.card α = population (∑ a, unitTally (f a)) := by
  rw [map_sum]
  simp only [unitTally_population,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

theorem positive_sum {α : Type} [Fintype α] (f : α → ℤˣ) :
    Fintype.card {a // f a = 1} = (∑ a, unitTally (f a)).1 := by
  rw [←indicator_card]
  change _ = (AddMonoidHom.fst ℕ ℕ) _
  rw [map_sum]
  exact sum_congr rfl fun a _ => (unitTally_positive (f a)).symm

theorem negative_sum {α : Type} [Fintype α] (f : α → ℤˣ) :
    Fintype.card {a // f a = -1} = (∑ a, unitTally (f a)).2 := by
  rw [←indicator_card]
  change _ = (AddMonoidHom.snd ℕ ℕ) _
  rw [map_sum]
  exact sum_congr rfl fun a _ => (unitTally_negative (f a)).symm

theorem card_from_counts {α : Type} [Fintype α] (f : α → ℤˣ) (c : Tally)
    (h : (∑ a, unitTally (f a)) = c) : Fintype.card α = c.1 + c.2 := by
  subst c
  exact population_sum f

theorem fiber_card_eq : Fintype.card Fiber = counts.1 + counts.2 :=
  card_from_counts (fun a : Fiber => BKWLatinSign.sign a.val.val.val) counts fiber_tally

theorem positive_card_eq : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = 1} = counts.1 :=
  (positive_sum (fun a : Fiber => BKWLatinSign.sign a.val.val.val)).trans (congrArg Prod.fst fiber_tally)

theorem negative_card_eq : Fintype.card {a : Fiber // BKWLatinSign.sign a.val.val.val = -1} = counts.2 :=
  (negative_sum (fun a : Fiber => BKWLatinSign.sign a.val.val.val)).trans (congrArg Prod.snd fiber_tally)

end MathPapers.Combinatorics.BKWLatinSevenCorrect
