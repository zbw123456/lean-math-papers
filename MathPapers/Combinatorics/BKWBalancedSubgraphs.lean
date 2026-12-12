import MathPapers.Combinatorics.BKWRectangleComponents
import MathPapers.Combinatorics.BKWThreeThree
import MathPapers.Combinatorics.BKWCoreTransfer

/-! Pull back an arbitrary mixed-list or local-profile theorem for a complete
square to its subgraphs, disjoint components, and degree-one extensions. -/
namespace MathPapers.Combinatorics.BKWBalancedSubgraphs

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleRestriction BKWRectangleSubgraphs BKWRectangleComponents CompleteTotalLists
open BKWThreeThree BKWThreeThreeCertificate BKWSectionSevenQuestions
variable {n m t : ℕ} {I : Type*}

def hostBudget (t v e : ℕ) := ∀ (L R : Fin t → Finset ℕ) (N : Fin t → Fin t → Finset ℕ),
  (∀ i, v ≤ (L i).card) → (∀ j, v ≤ (R j).card) → (∀ i j, e ≤ (N i j).card) →
  Nonempty (Coloring L R N)

theorem pullback_uniform (G : Multi n m) (P : Layout G I t t) {v e : ℕ} (host : hostBudget t v e) :
    mixedChoosable G v e := by
  intro V E hv he
  apply pullback_profile G P (fun _ => v) (fun _ => v) (fun _ _ => e) host V E _ he
  intro x
  cases h : (P.vertex x).2 <;> simpa [h] using hv x

theorem components (G : Multi n m) (side : Fin n → Bool) (hs : simple G) (bp : twoColor G univ side)
    (ht : 1 ≤ t) (size : ∀ x, (star G x).Nonempty →
      (part G side x false).card ≤ t ∧ (part G side x true).card ≤ t) {v e : ℕ}
    (host : hostBudget t v e) : mixedChoosable G v e := by
  let L := shoreLayout (component G univ) side G hs bp (component_edges G)
    (shore_bound _ _ _ _ ht (fun x hx => (size x hx).1))
    (shore_bound _ _ _ _ ht (fun x hx => (size x hx).2))
  exact pullback_uniform G L host

theorem three_profile (G : Multi n m) (P : Layout G I 3 3) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, (P.vertex x).2.elim (fun i => 3+i.val) (fun _ => 5) ≤ (V.get x).toFinset.card)
    (he : ∀ e, (if (P.edge e).2.1=(P.edge e).2.2 then 3 else 4) ≤ (E.get e).toFinset.card) :
    ∃ w, totalLegal G V E w := by
  apply pullback_profile G P (fun i => 3+i.val) (fun _ => 5) (fun i j => if i=j then 3 else 4) _ V E hv he
  intro L R N hl hr hn
  apply local_lists
  have covers : ∀ s : Fin 15, (∃ i, s=leftSlot i) ∨ (∃ j, s=rightSlot j) ∨ ∃ i j, s=edgeSlot i j := by decide
  have ls : ∀ i, degreeAt (leftSlot i)+1=3+i.val := by decide
  have rs : ∀ j, degreeAt (rightSlot j)+1=5 := by decide
  have es : ∀ i j, degreeAt (edgeSlot i j)+1=(if i=j then 3 else 4) := by decide
  intro s
  obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ := covers s
  · rw [slots_left]
    exact Nat.lt_of_succ_le ((ls i).le.trans (hl i))
  · rw [slots_right]
    exact Nat.lt_of_succ_le ((rs j).le.trans (hr j))
  · rw [slots_edge]
    exact Nat.lt_of_succ_le ((es i j).le.trans (hn i j))

theorem three_components (G : Multi n m) (side : Fin n → Bool) (hs : simple G)
    (bp : twoColor G univ side) (size : ∀ x, (star G x).Nonempty →
      (part G side x false).card ≤ 3 ∧ (part G side x true).card ≤ 3) : mixedChoosable G 5 4 :=
  components G side hs bp (by decide : 1 ≤ 3) size five_four

theorem core_components (G : Multi n m) (cap : maxDegree G ≤ t) (ht : 1 ≤ t)
    (side : Fin (BKWNineRestriction.size (BKWCoreSets.core G)) → Bool) (hs : simple (BKWCoreTransfer.graph G))
    (bp : twoColor (BKWCoreTransfer.graph G) univ side)
    (size : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) side x false).card ≤ t ∧
      (part (BKWCoreTransfer.graph G) side x true).card ≤ t)
    (host : hostBudget t (t+2) (t+1)) : mixedChoosable G (t+2) (t+1) :=
  BKWCoreTransfer.lift_mixed G cap (components _ side hs bp ht size host)

end MathPapers.Combinatorics.BKWBalancedSubgraphs
