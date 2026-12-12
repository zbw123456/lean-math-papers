import MathPapers.Combinatorics.BKWFullContactReserve

namespace MathPapers.Combinatorics.BKWFullContactShared
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWTripleContactEmbed BKWTripleContactTwin BKWContactStarTree BKWContactStarFault
open BKWFullContactSingle
open BKWFullContactDisjoint
open BKWFullContactReserve

theorem gather (X Y : Nodes n) (V : Input n ℕ) (u) (hu : u∈X)
    (size : X.card=3) (num : Y.card=2) (F : Finset ℕ)
    (room : 6≤(V.get u).toFinset.card)
    (few : ((V.get u).toFinset \ F).card≤1)
    (clean : ∀ i∈X, ∀ j∈Y, BKWContactStarTree.close V i j) :
    ∃ c∈F, (∀ i∈X, c∈(V.get i).toFinset) ∧ ∀ j∈Y, c∈(V.get j).toFinset := by
  let P := (V.get u).toFinset
  let L (v) := P \ (V.get v).toFinset
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<Y.card)
  let K (i) := (V.get v).toFinset \ (V.get i).toFinset
  have cap : (Y.biUnion L).card≤2 := calc
    _ ≤ ∑ j ∈ Y, (L j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Y, 1 := sum_le_sum fun j hj => (clean u hu j hj).1
    _ = _ := by simp [num]
  have low : ((X.erase u).biUnion K).card≤2 := calc
    _ ≤ ∑ i ∈ X.erase u, (K i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X.erase u, 1 := sum_le_sum fun i hi => (clean i (mem_of_mem_erase hi) v hv).2
    _ = _ := by simp [card_erase_of_mem hu,size]
  have count : ((P \ F) ∪ (Y.biUnion L ∪ (X.erase u).biUnion K)).card≤5 := by
    refine le_trans (card_union_le _ _) ?_
    have := card_union_le (Y.biUnion L) ((X.erase u).biUnion K)
    change (P \ F).card≤1 at few
    omega
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt count room)
  have f : c∈F := by
    by_contra miss
    exact out (mem_union_left _ (mem_sdiff.mpr ⟨hc,miss⟩))
  have all (j) (hj : j∈Y) : c∈(V.get j).toFinset := by
    by_contra miss
    exact out (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hc,miss⟩⟩)))
  refine ⟨c,f,?_,all⟩
  intro i hi
  by_cases ne : i=u
  · subst i; exact hc
  by_contra miss
  exact out (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_erase.mpr ⟨ne,hi⟩,mem_sdiff.mpr ⟨all v hv,miss⟩⟩)))

theorem clustered (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (r) (hr : r∈shoreSet s false) (miss : ¬linked G r y) :
    ∃ x∈shoreSet s false, (∃ v∈(hard G s).erase y, ¬BKWContactStarTree.close V x v) ∧
      ∀ u∈(shoreSet s false).erase x, ∀ z∈(hard G s).erase y, BKWContactStarTree.close V u z := by
  let Y := (hard G s).erase y
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show Y.card=2 by unfold Y; rw [card_erase_of_mem hy,num])
  have ma : a∈Y := by simp [eq]
  have mb : b∈Y := by simp [eq]
  obtain ⟨x,hx,p⟩ := BKWFullContactDisjoint.faulty G s bp V E hv he bad width num a
  obtain ⟨z,hz,q⟩ := BKWFullContactDisjoint.faulty G s bp V E hv he bad width num b
  have ba : b∈(hard G s).erase a := mem_erase.mpr ⟨ab.symm,mem_of_mem_erase mb⟩
  have a' : a∈(hard G s).erase b := mem_erase.mpr ⟨ab,mem_of_mem_erase ma⟩
  have same : z=x := by
    by_contra ne
    exact q (clean G s bp V E hv he bad width num y hy r hr miss x hx a ma p z (mem_erase.mpr ⟨ne,hz⟩) b ba (mem_erase.mp mb).1)
  subst z
  refine ⟨x,hx,⟨a,ma,p⟩,?_⟩
  intro u hu t ht
  change t∈Y at ht
  rw [eq] at ht
  rcases mem_insert.mp ht with i|i
  · subst t
    exact clean G s bp V E hv he bad width num y hy r hr miss x hx b mb q u hu a a' (mem_erase.mp ma).1
  rw [mem_singleton.mp i]
  exact clean G s bp V E hv he bad width num y hy r hr miss x hx a ma p u hu b ba (mem_erase.mp mb).1

end MathPapers.Combinatorics.BKWFullContactShared
