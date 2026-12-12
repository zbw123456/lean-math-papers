import MathPapers.Combinatorics.BKWDetach

namespace MathPapers.Combinatorics.BKWDetachLeaf
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenBlock BKWBipartitePart
open BKWNineRestriction BKWCoreTransfer BKWCoreInduced BKWRectangleSubgraphs
open BKWSevenChoice BKWCrownEdgeRows BKWCrownEdgeFill
open BKWThreeBankVolume
open BKWDetachPoints
open BKWDetachEdges
open BKWDetachSelect
open BKWFourDisjointProfile BKWFourTwoOverlap
open BKWDetachProfile BKWFourBankLists BKWFourDisjointShared
open BKWDetach

theorem leaf_balance (G : Multi n m) (x y) (leaf : ∀ e, incident G y e → incident G x e)
    (ne : x≠y) : balanced G {y} := by
  intro u hu e ie v ve vu
  have eq := mem_singleton.mp hu
  subst u
  have vx : v=x := by
    rcases BKWFourBankHall.ends G x y e ne (leaf e ie) ie with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [incident,p,q] at ve <;> tauto
  subst v
  apply card_le_card
  intro i hi
  have hit := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rcases hit with h|h <;> simp [h]⟩,leaf i hit⟩

theorem leaf (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x y) (side : y∈shoreSet s true) (linked : linked G x y)
    (only : ∀ e, incident G y e → incident G x e) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  have ne : x≠y := fun h => bp x (mem_univ _) y (mem_univ _) linked (congrArg s h)
  have sub : nbr G univ y⊆{x} := by
    intro v hv
    have link := (mem_filter.mp hv).2
    have vy := (bp y (mem_univ _) v (mem_univ _) link).symm
    obtain ⟨e,ye,ve⟩ : ∃ e, incident G y e ∧ incident G v e := by
      obtain ⟨e,h|h⟩ := link
      · exact ⟨e,.inl h.1.symm,.inr h.2.symm⟩
      · exact ⟨e,.inr h.2.symm,.inl h.1.symm⟩
    have vny : v≠y := fun q => vy (congrArg s q)
    apply mem_singleton.mpr
    rcases BKWFourBankHall.ends G x y e ne (only e ye) ye with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [incident,p,q] at ve <;> tauto
  have easy : y∉hard G s := by
    intro h
    have := (mem_filter.mp h).2
    have := card_le_card sub
    have := card_singleton x
    have := degree_le_max G y
    omega
  refine BKWDetach.mixed G s bp width num {y} (singleton_subset_iff.mpr side)
    (disjoint_singleton_left.mpr easy) ?_ (leaf_balance G x y only ne)
  obtain ⟨e,h|h⟩ := linked
  · exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inr (mem_singleton.mpr h.2)⟩⟩
  · exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inl (mem_singleton.mpr h.1)⟩⟩

end MathPapers.Combinatorics.BKWDetachLeaf
