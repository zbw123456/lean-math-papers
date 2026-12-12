import MathPapers.Combinatorics.BKWSixSubgraphs
import MathPapers.Combinatorics.BKWCoreFringeBudget

/-! Lift the six-square profile through an arbitrary leaf-pruning forest.
Core lists retain their individual side budgets and are preserved by the solver. -/
namespace MathPapers.Combinatorics.BKWSixCoreSubgraphs

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleSubgraphs BKWRectangleComponents BKWSectionSevenQuestions BKWNineRestriction
open BKWCoreSets BKWCoreInduced BKWSevenPaint BKWSixSubgraphs BKWForestRank

variable {n m : ℕ}

theorem core_profile (G : Multi n m) (cap : maxDegree G ≤ 6)
    (side : Fin (size (core G)) → Bool) (hs : simple (BKWCoreTransfer.graph G))
    (bp : twoColor (BKWCoreTransfer.graph G) univ side)
    (sizes : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) side x false).card ≤ 6 ∧
      (part (BKWCoreTransfer.graph G) side x true).card ≤ 6)
    (V : Input n ℕ) (E : Input m ℕ)
    (hc : ∀ x, shoreBudget (side x) ≤ (V.get (embed (core G) x)).toFinset.card)
    (edges : ∀ e, 7 ≤ (E.get e).toFinset.card)
    (fringe : ∀ x, x∉core G → ∀ S, x∈S → (nbr G S x).card ≤ 1 → BKWCoreListProfile.room G (lists V E) S x) :
    ∃ w, totalLegal G V E w := by
  obtain ⟨⟨v,c⟩,ok⟩ := components_profile (BKWCoreTransfer.graph G) side hs bp sizes
    (takeInput (core G) V) (takeInput (rows G (core G)) E) (by intro i; simpa using hc i)
    (by intro e; simpa using edges (embed (rows G (core G)) e))
  obtain ⟨a,b,_,legal,_⟩ := BKWCoreListProfile.solve_correct G V E v c cap edges fringe ok
  exact ⟨(a,b),legal⟩

theorem core_parallel (G : Multi n m) (cap : maxDegree G ≤ 6)
    (side : Fin (size (core G)) → Bool) (hs : simple (BKWCoreTransfer.graph G))
    (bp : twoColor (BKWCoreTransfer.graph G) univ side)
    (sizes : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) side x false).card ≤ 6 ∧
      (part (BKWCoreTransfer.graph G) side x true).card ≤ 6)
    (V : Input n ℕ) (E : Input m ℕ)
    (hc : ∀ x, shoreBudget (side x) ≤ (V.get (embed (core G) x)).toFinset.card)
    (edges : ∀ e, 7 ≤ (E.get e).toFinset.card)
    (k : Fin n → ℕ) (multiplicities : ∀ x, x∉core G → ∀ y, (BKWCoreFringeBudget.bundle G x y).card ≤ k x)
    (outside : ∀ x, x∉core G → k x+2 ≤ (V.get x).toFinset.card) : ∃ w, totalLegal G V E w :=
  core_profile G cap side hs bp sizes V E hc edges fun x hx _ _ leaf =>
    BKWCoreFringeBudget.enough G (lists V E) leaf (multiplicities x hx) (outside x hx)

theorem induced_simple (G : Multi n m) (S : Nodes n) (hs : simple G) : simple (induced G S) := by
  intro e f eq
  have ee := congrArg (Sym2.map (embed S)) eq
  change Sym2.map (embed S) s((induced G S).first.get e,(induced G S).second.get e) =
    Sym2.map (embed S) s((induced G S).first.get f,(induced G S).second.get f) at ee
  simp only [Sym2.map_pair_eq,first_end,second_end] at ee
  exact (embed (rows G S)).injective (hs ee)

theorem core_simple (G : Multi n m) (cap : maxDegree G ≤ 6) (simpleG : simple G)
    (side : Fin (size (core G)) → Bool)
    (bp : twoColor (BKWCoreTransfer.graph G) univ side)
    (sizes : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) side x false).card ≤ 6 ∧
      (part (BKWCoreTransfer.graph G) side x true).card ≤ 6)
    (V : Input n ℕ) (E : Input m ℕ)
    (hc : ∀ x, shoreBudget (side x) ≤ (V.get (embed (core G) x)).toFinset.card)
    (edges : ∀ e, 7 ≤ (E.get e).toFinset.card)
    (outside : ∀ x, x∉core G → 3 ≤ (V.get x).toFinset.card) : ∃ w, totalLegal G V E w :=
  core_profile G cap side (induced_simple G (core G) simpleG) bp sizes V E hc edges fun x hx _ _ leaf =>
    BKWCoreFringeBudget.simple_room G (lists V E) simpleG leaf (outside x hx)

theorem core_uniform (G : Multi n m) (cap : maxDegree G ≤ 6)
    (side : Fin (size (core G)) → Bool) (hs : simple (BKWCoreTransfer.graph G))
    (bp : twoColor (BKWCoreTransfer.graph G) univ side)
    (sizes : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) side x false).card ≤ 6 ∧
      (part (BKWCoreTransfer.graph G) side x true).card ≤ 6) : mixedChoosable G 8 7 :=
  BKWCoreTransfer.lift_mixed G cap (components_uniform _ side hs bp sizes)

end MathPapers.Combinatorics.BKWSixCoreSubgraphs
