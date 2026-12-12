import MathPapers.Combinatorics.BKWThreeFullLeak

namespace MathPapers.Combinatorics.BKWThreeFullShared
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

theorem covered (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x y) (link : linked G x y) (sat : (star G y).card=maxDegree G)
    (no : ¬leaks G V E x y) :
    maxDegree G+1≤((V.get x).toFinset ∩ (V.get y).toFinset).card := by
  obtain ⟨i,hix,hiy⟩ : ∃ i, incident G x i ∧ incident G y i := by
    obtain ⟨i,h|h⟩ := link
    · exact ⟨i,.inl h.1.symm,.inr h.2.symm⟩
    · exact ⟨i,.inr h.2.symm,.inl h.1.symm⟩
  have le : (star G y).card≤endpointMax G i := by
    unfold endpointMax
    rcases hiy with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  rw [sat] at le
  have sub : (E.get i).toFinset⊆(V.get x).toFinset ∩ (V.get y).toFinset := by
    intro c hc
    by_contra miss
    exact no ⟨i,hix,hiy,c,List.mem_toFinset.mp hc,miss⟩
  exact (Nat.add_le_add_right le 1).trans ((he i).trans (card_le_card sub))

theorem enough (G : Multi n m) (s : Fin n → Bool) (num : (hard G s).card=3)
    (x) (size : (star G x).card+1=maxDegree G) (adj : nbr G (hard G s) x=hard G s) :
    4≤maxDegree G := by
  have sub : nbr G (hard G s) x⊆nbr G univ x := filter_subset_filter _ (subset_univ _)
  have b := (card_le_card sub).trans (neighbor_degree G univ x)
  rw [adj,num] at b
  omega

theorem exists_leak (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s) :
    ∃ y∈hard G s, leaks G V E x y := by
  by_contra! h
  obtain ⟨tight,deg,size,adj⟩ := BKWFourMixed.profile G s bp V E hv he bad width num x hx
  have high := enough G s num x deg adj
  let P := (V.get x).toFinset
  let loss (y) := P \ (V.get y).toFinset
  have tiny (y) (hy : y∈hard G s) : (loss y).card≤1 := by
    have link := (mem_filter.mp (show y∈nbr G (hard G s) x by rw [adj]; exact hy)).2
    have sat := (saturated G s V (standard G s V hv) y (tight ▸ hy)).1
    have := covered G V E he x y link sat (h y hy)
    have := card_sdiff_add_card_inter (V.get x).toFinset (V.get y).toFinset
    unfold loss P
    omega
  have cap : ((hard G s).biUnion loss).card≤3 := calc
    _ ≤ ∑ y ∈ hard G s, (loss y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ hard G s, 1 := sum_le_sum tiny
    _ = _ := by simp [num]
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (by unfold P; omega : ((hard G s).biUnion loss).card<P.card)
  apply bad
  refine BKWFourDisjointShared.common G s bp V E hv he c ?_
  intro y hy
  by_contra miss
  exact out (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨hc,miss⟩⟩)

end MathPapers.Combinatorics.BKWThreeFullShared
