import MathPapers.Combinatorics.BKWThreeFullShared

namespace MathPapers.Combinatorics.BKWThreeFullTwin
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

open BKWThreeFullResidual
open BKWThreeFullForce
open BKWThreeFullLeak
open BKWThreeFullShared

theorem adjacent (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (w) (ok : coloring G E w) (u v) (hu : u∈(shoreSet s false).erase x)
    (hv' : v∈(shoreSet s false).erase x) :
    ∃ t∈hard G s, linked G u t ∧ linked G v t := by
  let A := nbr G (hard G s) u
  let B := nbr G (hard G s) v
  have us : 2≤A.card := row_degree G s bp V E hv bad width num w ok x hx u hu
  have vs : 2≤B.card := row_degree G s bp V E hv bad width num w ok x hx v hv'
  have sub : A ∪ B⊆hard G s := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card sub
  have := card_union_add_card_inter A B
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<(A ∩ B).card)
  obtain ⟨a,b⟩ := mem_inter.mp ht
  exact ⟨t,(mem_filter.mp a).1,(mem_filter.mp a).2,(mem_filter.mp b).2⟩

theorem at_most_one (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (y) (hy : y∈hard G s) (ly : leaks G V E x y)
    (z) (hz : z∈(hard G s).erase y) : ¬leaks G V E x z := by
  intro lz
  obtain ⟨tight,deg,_,adj⟩ := BKWFourMixed.profile G s bp V E hv he bad width num x hx
  have high := enough G s num x deg adj
  have clean (u) (hu : u∈(shoreSet s false).erase x) (t) (ht : t∈hard G s) :
      ¬leaks G V E u t := by
    by_cases h : t=y
    · subst t
      exact (wall G s bp V E hv he bad width num x hx z (mem_of_mem_erase hz) lz u hu).2 y
        (mem_erase.mpr ⟨(mem_erase.mp hz).1.symm,hy⟩)
    exact (wall G s bp V E hv he bad width num x hx y hy ly u hu).2 t (mem_erase.mpr ⟨h,ht⟩)
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<((shoreSet s false).erase x).card by
    rw [card_erase_of_mem (mem_sdiff.mp hx).1,width]; decide)
  refine common_of_close G s bp V E hv he bad width num x hx (by omega) u hu ?_
  intro v hv'
  obtain ⟨t,ht,p,q⟩ := adjacent G s bp V E hv bad width num x hx w ok u v hu hv'
  obtain ⟨sat,sz⟩ := saturated G s V (standard G s V hv) t (tight ▸ ht)
  exact close_pair _ _ _ (covered G V E he u t p sat (clean u hu t ht))
    (covered G V E he v t q sat (clean v hv' t ht))
    (wall G s bp V E hv he bad width num x hx y hy ly u hu).1 sz.le

end MathPapers.Combinatorics.BKWThreeFullTwin
