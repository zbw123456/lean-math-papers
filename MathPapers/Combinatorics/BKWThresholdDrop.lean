import MathPapers.Combinatorics.BKWThresholdApplications
import MathPapers.Combinatorics.BKWRectangleComponents

/-! Drop the residual maximum degree by just one to apply BKW Theorem C. -/
namespace MathPapers.Combinatorics.BKWThresholdDrop
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreReduction
  BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions BKWNineRestriction
variable {n m D : ℕ}

def Bip (G : Multi n m) := ∃ b, twoColor G univ b

theorem inherited (G : Multi n m) (bp : Bip G) (a b) : Bip (graph G a b) := by
  obtain ⟨c,h⟩ := bp
  exact ⟨_,BKWCoreCircuits.induced_twoColor G _ (b := c) fun x _ y _ => h x (mem_univ _) y (mem_univ _)⟩

theorem small (G : Multi n m) (bp : Bip G) (low : maxDegree G ≤ 2) (cap : maxDegree G ≤ D) :
    mixedChoosable G (D+2) (D+1) :=
  monotone_lists G (BKWRectangleComponents.small_degree G bp low) (by omega) (by omega)

theorem slack (G : Multi n m) (bp : Bip G) (drop : maxDegree G < D) :
    mixedChoosable G (D+2) (D+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low drop.le
  intro V E hv he
  obtain ⟨w,_,ok⟩ := BKWSectionSeven.theorem_C G V E bp (by omega)
    (fun x => le_trans (by omega) (hv x)) (fun e => le_trans (by omega) (he e))
  exact ⟨w,ok⟩

theorem drop (G : Multi n m) (bp : Bip G)
    (d : maxDegree (graph G (D+2) (D+1)) < D) : mixedChoosable G (D+2) (D+1) :=
  (iff_kernel ..).mpr (slack _ (inherited G bp _ _) d)

theorem maximum (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (bad : ¬ mixedChoosable G (D+2) (D+1)) : maxDegree (graph G (D+2) (D+1)) = D :=
  le_antisymm ((max_induced G _).trans cap) (le_of_not_gt fun h => bad (drop G bp h))

theorem shrink {S : Nodes n} (proper : S ≠ univ) : size S < n := by
  have eq : size S = S.card := by
    simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card (map_all S)
  rw [eq]
  simpa using card_lt_card (show S ⊂ univ from ssubset_univ_iff.mpr proper)

end MathPapers.Combinatorics.BKWThresholdDrop
