import MathPapers.Combinatorics.BKWThreeBankCore

namespace MathPapers.Combinatorics.BKWThreeBankExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBank BKWThreeBankVolume

def sample : Multi 6 12 :=
  ⟨#v[0,0,0,1,1,1,2,2,2,3,4,5],#v[3,4,5,3,4,5,3,4,5,0,1,2],by decide⟩

def side (x : Fin 6) := decide (3≤x.val)

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

set_option maxHeartbeats 2000000 in
theorem profile : maxDegree sample=4 ∧ (hard sample side).card=3 ∧
    (∀ x, (star sample x).card=4 ∧ (nbr sample univ x).card=3) ∧
    (shoreSet side false).card=3 := by decide

theorem parallel : mixedChoosable sample 6 5 := by
  have h := width_three sample side bipartite ((min_le_left _ _).trans profile.2.2.2.le)
  rwa [profile.1] at h

def emptyGraph : Multi 0 0 := ⟨#v[],#v[],by decide⟩

theorem empty : mixedChoosable emptyGraph 2 1 := by
  have bp : twoColor emptyGraph univ (fun _ => false) := by intro x; exact Fin.elim0 x
  have h := BKWThreeBankCore.seven emptyGraph _ bp (by decide)
  rwa [show maxDegree emptyGraph=0 by decide] at h

end MathPapers.Combinatorics.BKWThreeBankExamples
