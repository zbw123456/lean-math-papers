import MathPapers.Combinatorics.BKWTwoBank
import MathPapers.Combinatorics.BKWSmallComponents

/-! Arbitrary parallel multiplicities on narrow supports, plus
componentwise applications inside the support two-core. -/
namespace MathPapers.Combinatorics.BKWTwoBankWidth
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWBalancedOrder BKWSectionSevenQuestions BKWRectangleSubgraphs
open BKWCoreInduced BKWCoreSets BKWCoreCircuits BKWSmallComponents BKWNineRestriction
variable {n m : ℕ}

theorem iterations (V : Input n ℕ) :
    BKWTwoBankFixed.budget (fun x => (V.get x).toFinset)≤∑ x, (V.get x).length :=
  sum_le_sum (fun _ _ => List.toFinset_card_le ..)

theorem narrow (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤2) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWTwoBank.two G s bp
  intro y hy
  refine (card_le_card ?_).trans width
  intro x hx
  have ne := bp y (mem_univ _) x (mem_univ _) (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by cases h : s x <;> simp_all⟩

theorem width_two (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : min (shoreSet s false).card (shoreSet s true).card≤2) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rcases min_le_iff.mp width with h|h
  · exact narrow G s bp h
  · exact narrow G (fun x => !(s x)) (flip G bp) (by simpa [shoreSet] using h)

def localShape (G : Multi n m) := ∀ x, ∃ s, twoColor G (component G univ x) s ∧
  ∀ y∈component G univ x, s y=true → (nbr G univ y).card≤2

theorem components (G : Multi n m) (bound : localShape G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWComponentAssembly.mixed
  intro x V E hv he
  let S := component G univ x
  have cap := induced_cap G S
  obtain ⟨s,bp,low⟩ := bound x
  have shape (y) (hy : (s ∘ embed S) y=true) : (nbr (induced G S) univ y).card≤2 := by
    rw [neighbors_size]
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (low _ (member S y) hy)
  exact BKWTwoBank.two (induced G S) (s ∘ embed S) (induced_twoColor G S bp) shape V E
    (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem lift (G : Multi n m) (bound : localShape (BKWCoreTransfer.graph G)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  have cap := induced_cap G (core G)
  exact components _ bound V E (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

end MathPapers.Combinatorics.BKWTwoBankWidth
