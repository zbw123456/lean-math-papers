import MathPapers.Combinatorics.BKWThresholdRegular

/-! K₃,₃ separates choosing the edge assignment before and after the vertex lists. -/
namespace MathPapers.Combinatorics.BKWThresholdOrder
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring BKWDecomposition BKWThresholdFixed ERTCoreLists BKWThresholdSharp

theorem no_demand : ¬ Demand H (fun _ => 5) := by
  intro h
  exact blocked (sufficient H _ E w legal h V (fun x => (widths.1 x).ge))

theorem not_two : ¬ twoOn H univ := by
  intro h
  exact no_demand ((iff_universal H _ 0).mp
    ((BKWThresholdRegular.regular H (D := 3) (by decide) 0).mpr h))

theorem no_budget (b : ℕ) : ¬ Universal H (fun _ => 5) b :=
  mt (iff_universal H _ b).mp no_demand

theorem adversary (F : Input 9 ℕ) (z : Vector ℕ 9) (good : coloring H F z) :
    ∃ U : Input 6 ℕ, (∀ x, 5 ≤ (U.get x).toFinset.card) ∧ ¬ ∃ v, totalLegal H U F (v,z) := by
  have bad := mt (iff_demand H (fun _ => 5) F z good).mp no_demand
  unfold Extends at bad
  push_neg at bad
  obtain ⟨U,wide,fail⟩ := bad
  exact ⟨U,wide,fun ⟨v,h⟩ => fail v h⟩

theorem repair (F : Input 9 ℕ) (room : ∀ e, 4 ≤ (F.get e).toFinset.card)
    (z : Vector ℕ 9) (good : coloring H F z) :
    ∃ U : Input 6 ℕ, (∀ x, 5 ≤ (U.get x).toFinset.card) ∧
      (¬ ∃ v, totalLegal H U F (v,z)) ∧ ∃ t, totalLegal H U F t ∧ t.2 ≠ z := by
  obtain ⟨U,wide,fail⟩ := adversary F z good
  obtain ⟨⟨v,c⟩,ok⟩ := BKWThreeThree.conjecture_C_three_three U F wide room
  refine ⟨U,wide,fail,(v,c),ok,?_⟩
  change c ≠ z
  intro eq
  subst c
  exact fail ⟨v,ok⟩

end MathPapers.Combinatorics.BKWThresholdOrder
