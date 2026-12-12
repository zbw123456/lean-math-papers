import MathPapers.Combinatorics.BKWComponentAssembly
import MathPapers.Combinatorics.BKWCubicNineOrder

/-! No bound on how many small connected pieces occur in the core. -/
namespace MathPapers.Combinatorics.BKWSmallComponents
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder
variable {n m : ℕ}

theorem induced_cap (G : Multi n m) (S : Nodes n) : maxDegree (induced G S) ≤ maxDegree G := by
  apply Finset.sup_le
  exact fun x _ => (induced_degree G S x).trans (BKWSectionSeven.degree_le_max G _)

theorem eight (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x, size (component G univ x) ≤ 8) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWComponentAssembly.mixed
  intro x V E hv he
  let S := component G univ x
  have cap := induced_cap G S
  apply BKWCubicEight.eight (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) (ord x) V E
  · exact fun v => (Nat.add_le_add_right cap 2).trans (hv v)
  · exact fun e => (Nat.add_le_add_right cap 1).trans (he e)

theorem core_eight (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x, size (component (BKWCoreTransfer.graph G) univ x) ≤ 8) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  let H := induced G S
  have cap := induced_cap G S
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  apply eight H (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ord V E
  · exact fun v => (Nat.add_le_add_right cap 2).trans (hv v)
  · exact fun e => (Nat.add_le_add_right cap 1).trans (he e)

theorem nine_subcubic (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : ∀ x, size (component G univ x)≤9) : mixedChoosable G 5 4 := by
  apply BKWComponentAssembly.mixed
  intro x
  let S := component G univ x
  exact BKWCubicNineOrder.subcubic (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ((induced_cap G S).trans cap) (ord x)

theorem core_nine_subcubic (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : ∀ x, size (component (BKWCoreTransfer.graph G) univ x)≤9) :
    mixedChoosable G 5 4 := by
  apply BKWCoreTransfer.lift_mixed G (D:=3) cap
  let S := core G
  exact nine_subcubic (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ((induced_cap G S).trans cap) ord

end MathPapers.Combinatorics.BKWSmallComponents
