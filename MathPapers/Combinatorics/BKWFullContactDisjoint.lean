import MathPapers.Combinatorics.BKWFullContactSingle

namespace MathPapers.Combinatorics.BKWFullContactDisjoint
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

theorem prepare (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (r) (hr : r∈shoreSet s false) (miss : ¬linked G r y)
    (x) (hx : x∈shoreSet s false) (v) (mv : v∈(hard G s).erase y)
    (fault : ¬BKWContactStarTree.close V x v)
    (u) (hu : u∈(shoreSet s false).erase x) (t) (ht : t∈(hard G s).erase v)
    (f) (uf : incident G u f) (tf : incident G t f)
    (d) (df : d∈E.get f) :
    ∃ w : Vector ℕ m, w.get f=d ∧ (paletteAt G V w u).card≤2 ∧
      (t≠y → (paletteAt G V w t).card≤2) := by
  obtain ⟨e,xe,ve,c,ce,force⟩ := far G V E hv he x v
    (linked_elsewhere G s bp V E hv he bad width num y hy r hr miss x hx v mv) fault
  have uh := mem_of_mem_erase hu
  have vh := mem_of_mem_erase mv
  have th := mem_of_mem_erase ht
  obtain ⟨w,ok,ec,fd⟩ := duo G s bp E he x u v t
    (mem_filter.mp hx).2 (mem_filter.mp uh).2
    (mem_filter.mp (mem_filter.mp vh).1).2 (mem_filter.mp (mem_filter.mp th).1).2
    (mem_erase.mp hu).1 (mem_erase.mp ht).1 e f xe ve uf tf c d ce df
  have cap := BKWFullContactSingle.single G s bp V E hv bad width num y hy r hr miss w ok
  refine ⟨w,fd,?_⟩
  rcases force w ec with a|a
  · exact ⟨cap x hx a u (mem_union_left _ hu),fun ne =>
      cap x hx a t (mem_union_right _ (mem_erase.mpr ⟨ne,th⟩))⟩
  refine ⟨?_,fun _ => no_cols G s bp V E hv bad width num w ok v vh a t ht⟩
  by_contra! h
  have := cap u uh h v (mem_union_right _ mv)
  omega

theorem clean (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (r) (hr : r∈shoreSet s false) (miss : ¬linked G r y)
    (x) (hx : x∈shoreSet s false) (v) (mv : v∈(hard G s).erase y)
    (fault : ¬BKWContactStarTree.close V x v)
    (u) (hu : u∈(shoreSet s false).erase x) (t) (ht : t∈(hard G s).erase v) (ne : t≠y) : BKWContactStarTree.close V u t := by
  have link := linked_elsewhere G s bp V E hv he bad width num y hy r hr miss u (mem_of_mem_erase hu) t
    (mem_erase.mpr ⟨ne,mem_of_mem_erase ht⟩)
  obtain ⟨f,uf,tf⟩ : ∃ f, incident G u f ∧ incident G t f := by
    obtain ⟨f,h|h⟩ := link
    · exact ⟨f,.inl h.1.symm,.inr h.2.symm⟩
    · exact ⟨f,.inr h.2.symm,.inl h.1.symm⟩
  refine near G V E hv he u t f uf tf ?_
  intro d df
  obtain ⟨w,eq,p,q⟩ := prepare G s bp V E hv he bad width num y hy r hr miss x hx v mv fault u hu t ht f uf tf d df
  exact ⟨w,eq,p,q ne⟩

theorem faulty (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (v : Fin n) :
    ∃ x∈shoreSet s false, ¬BKWContactStarTree.close V x v := by
  by_contra! h
  let L (u) := (V.get v).toFinset \ (V.get u).toFinset
  have few : ((shoreSet s false).biUnion L).card≤4 := calc
    _ ≤ ∑ u ∈ shoreSet s false, (L u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ shoreSet s false, 1 := sum_le_sum fun u hu => (h u hu).2
    _ = _ := by simp [width]
  have high := BKWSparseTailSmall.degree G s bp V E hv he bad width num
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (show ((shoreSet s false).biUnion L).card<(V.get v).toFinset.card by have := hv v; omega)
  apply bad
  refine BKWThreeBankCommon.common G s bp V E hv he c ?_
  intro u hu
  apply List.mem_toFinset.mp
  by_contra miss'
  exact out (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hc,miss'⟩⟩)

end MathPapers.Combinatorics.BKWFullContactDisjoint
