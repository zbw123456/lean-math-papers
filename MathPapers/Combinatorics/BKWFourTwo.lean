import MathPapers.Combinatorics.BKWFourTwoExact

namespace MathPapers.Combinatorics.BKWFourTwo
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
theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card=2) : ∃ t, totalLegal G V E t := by
  by_contra bad
  have tightness := exact_rows G s bp V E hv bad width num sat
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(unsat G s).card by rw [count G s width sat]; decide)
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  have eq := ((tightness w ok).2 x hx).1
  obtain ⟨size,fixed⟩ := row_fixed G s bp V E hv he x hx (fun u hu => ((tightness u hu).2 x hx).2)
  let P := (V.get x).toFinset
  let loss (y) := P \ (V.get y).toFinset
  have tiny (y) (hy : y∈hard G s) : (loss y).card≤1 := by
    have adj : linked G x y := (mem_filter.mp
      (show y∈nbr G (hard G s) x from eq.symm ▸ hy)).2
    obtain ⟨i,hix,hiy⟩ : ∃ i, incident G x i ∧ incident G y i := by
      obtain ⟨i,h|h⟩ := adj
      · exact ⟨i,.inl h.1.symm,.inr h.2.symm⟩
      · exact ⟨i,.inr h.2.symm,.inl h.1.symm⟩
    have le : (star G y).card≤endpointMax G i := by
      unfold endpointMax
      rcases hiy with h|h
      · rw [h]; exact le_max_left ..
      · rw [h]; exact le_max_right ..
    have := (hv y).trans (residual_count G V w y)
    have small := (tightness w ok).1 y hy
    unfold paletteAt at small
    have fy := BKWFourBankPair.forced G s bp V E (standard G s V hv) he y
      (fun u hu => (tightness u hu).1 y hy)
    have both : (E.get i).toFinset⊆P ∩ (V.get y).toFinset :=
      subset_inter (fixed i hix) (fy.2 i hiy)
    have := (he i).trans (card_le_card both)
    have := card_sdiff_add_card_inter P (V.get y).toFinset
    have card : P.card=maxDegree G+2 := size
    unfold loss
    omega
  have cap : ((hard G s).biUnion loss).card≤3 := calc
    _ ≤ ∑ y ∈ hard G s, (loss y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ hard G s, 1 := sum_le_sum tiny
    _ = _ := by simp [num]
  have high : 3≤maxDegree G := by
    have bound := neighbor_degree G univ x
    have inc : nbr G (hard G s) x⊆nbr G univ x := filter_subset_filter _ (subset_univ _)
    have b := (card_le_card inc).trans (bound.trans (degree_le_max G x))
    rwa [eq,num] at b
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (by unfold P; omega : ((hard G s).biUnion loss).card<P.card)
  apply bad
  apply BKWFourDisjointShared.common G s bp V E hv he c
  intro y hy
  by_contra miss
  exact out (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨hc,miss⟩⟩)

theorem at_most_two (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card≤2) : ∃ t, totalLegal G V E t := by
  rcases Nat.eq_or_lt_of_le sat with h|h
  · exact local_lists G s bp V E hv he width num h
  · exact few_rows G s bp V E hv he width num (by omega)

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card≤2) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  fun V E hv he => at_most_two G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num sat

end MathPapers.Combinatorics.BKWFourTwo
