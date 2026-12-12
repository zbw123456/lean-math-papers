import MathPapers.Combinatorics.BKWThreeBank
import MathPapers.Combinatorics.BKWSmallComponents

namespace MathPapers.Combinatorics.BKWThreeBankCore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWCoreCircuits BKWCoreInduced BKWCoreSets BKWSmallComponents BKWNineRestriction BKWRectangleSubgraphs
open BKWThreeBank

theorem seven (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤7) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply width_three G s bp
  have := shore_sum s
  omega

def narrow (G : Multi n m) := ∀ x, ∃ s, twoColor G (component G univ x) s ∧
  (shoreSet (s ∘ embed (component G univ x)) false).card≤3

theorem components (G : Multi n m) (bound : narrow G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWComponentAssembly.mixed
  intro x V E hv he
  let S := component G univ x
  have cap := induced_cap G S
  obtain ⟨s,bp,low⟩ := bound x
  exact width_three (induced G S) (s ∘ embed S) (induced_twoColor G S bp)
    ((min_le_left _ _).trans low) V E
    (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem lift (G : Multi n m) (bound : narrow (BKWCoreTransfer.graph G)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWCoreTransfer.lift_mixed G le_rfl
  intro V E hv he
  have cap := induced_cap G (core G)
  exact components _ bound V E (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

end MathPapers.Combinatorics.BKWThreeBankCore
