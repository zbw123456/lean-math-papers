import MathPapers.Combinatorics.BKWPrimeMatchingLists
import MathPapers.Combinatorics.BKWBalancedSubgraphs

/-! Project component embeddings and low edge lists to prime square hosts.
The side budgets and matching positions are preserved under restriction. -/
namespace MathPapers.Combinatorics.BKWPrimeComponents
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSectionSevenQuestions
open BKWMatchingExtension BKWRectangleRestriction BKWBalancedSubgraphs BKWRectangleComponents
variable {n m p : ℕ} {I : Type*}

theorem profile (hp : p.Prime) (M : Finset (Pair p)) (mat : Matching M) (swap : Bool)
    (G : Multi n m) (P : Layout G I p p) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x,(P.vertex x).2.elim (fun _ => if swap then p+2 else p+1)
            (fun _ => if swap then p+1 else p+2) ≤ (V.get x).toFinset.card)
    (he : ∀ e,(if (P.edge e).2∈M then p else p+1) ≤ (E.get e).toFinset.card) : ∃ z,totalLegal G V E z := by
  apply pullback_profile G P (fun _ => if swap then p+2 else p+1) (fun _ => if swap then p+1 else p+2)
    (fun i j => if (i,j)∈M then p else p+1) _ V E hv he
  intro L R N left right edges
  apply BKWPrimeMatchingLists.prescribed hp M mat _ _ _ _ edges
  cases swap with
  | false => exact Or.inl ⟨left,right⟩
  | true => exact Or.inr ⟨left,right⟩

theorem uniform_host (hp : p.Prime) : hostBudget p (p+2) (p+1) := by
  intro L R N l r e
  apply BKWPrimeSquare.matching_lists hp _ _ _ (fun i => (Nat.le_succ _).trans (l i)) r
  intro i j
  split
  · exact (Nat.le_succ _).trans (e i j)
  · exact e i j

theorem separate_components (hp : p.Prime) (G : Multi n m) (side : Fin n → Bool) (hs : BKWRectangleSubgraphs.simple G)
    (bp : twoColor G univ side) (size : ∀ x,(star G x).Nonempty →
       (part G side x false).card≤p ∧ (part G side x true).card≤p) : mixedChoosable G (p+2) (p+1) :=
  components G side hs bp hp.one_lt.le size (uniform_host hp)

theorem prime_degree (G : Multi n m) (hp : (BKWShannon.maxDegree G).Prime) (side : Fin n → Bool)
    (hs : BKWRectangleSubgraphs.simple G) (bp : twoColor G univ side) (size : ∀ x,(star G x).Nonempty →
     (part G side x false).card≤BKWShannon.maxDegree G ∧ (part G side x true).card≤BKWShannon.maxDegree G) :
    mixedChoosable G (BKWShannon.maxDegree G+2) (BKWShannon.maxDegree G+1) :=
  separate_components hp G side hs bp size

end MathPapers.Combinatorics.BKWPrimeComponents
