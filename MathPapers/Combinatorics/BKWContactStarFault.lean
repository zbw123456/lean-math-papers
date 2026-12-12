import MathPapers.Combinatorics.BKWContactStarTree

namespace MathPapers.Combinatorics.BKWContactStarFault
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
open BKWContactLast
open BKWContactClean
open BKWThreeFullPairs
open BKWContactStarWing
open BKWContactStarSplit
open BKWContactStarTree

theorem vertex (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x e) (xe : incident G x e)
    (h : ∀ c∈E.get e, ∃ w : Vector ℕ m, w.get e=c ∧ (paletteAt G V w x).card≤2) :
    (star G x).card=maxDegree G ∧ (V.get x).toFinset.card=maxDegree G+2 ∧
    (E.get e).toFinset⊆(V.get x).toFinset := by
  obtain ⟨c,hc⟩ := card_pos.mp ((Nat.succ_pos _).trans_le (he e))
  obtain ⟨w,_,cap⟩ := h c (List.mem_toFinset.mp hc)
  have := hv x
  have := degree_le_max G x
  have := residual_count G V w x
  unfold paletteAt at cap
  refine ⟨by omega,by omega,?_⟩
  intro d hd
  obtain ⟨v,eq,sz⟩ := h d (List.mem_toFinset.mp hd)
  by_contra miss
  have many := BKWFourBankHall.extra G V v x e xe (by rw [eq]; exact miss) (by omega)
  unfold paletteAt at sz
  omega

theorem near (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x y e) (xe : incident G x e) (ye : incident G y e)
    (h : ∀ c∈E.get e, ∃ w : Vector ℕ m, w.get e=c ∧ (paletteAt G V w x).card≤2 ∧ (paletteAt G V w y).card≤2) :
    BKWContactStarTree.close V x y := by
  obtain ⟨d,p,a⟩ := vertex G V E hv he x e xe (fun c hc => by
    obtain ⟨w,eq,u,_⟩ := h c hc
    exact ⟨w,eq,u⟩)
  obtain ⟨_,q,b⟩ := vertex G V E hv he y e ye (fun c hc => by
    obtain ⟨w,eq,_,u⟩ := h c hc
    exact ⟨w,eq,u⟩)
  have cap : (star G x).card≤endpointMax G e := by
    unfold endpointMax
    rcases xe with h'|h'
    · rw [h']; exact le_max_left ..
    · rw [h']; exact le_max_right ..
  have big := (he e).trans (card_le_card (subset_inter a b))
  have l := card_sdiff_add_card_inter (V.get x).toFinset (V.get y).toFinset
  have r := card_sdiff_add_card_inter (V.get y).toFinset (V.get x).toFinset
  rw [inter_comm] at r
  exact ⟨by omega,by omega⟩

theorem far (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x y) (link : linked G x y) (no : ¬BKWContactStarTree.close V x y) :
    ∃ e, incident G x e ∧ incident G y e ∧ ∃ c∈E.get e, ∀ w : Vector ℕ m, w.get e=c →
      3≤(paletteAt G V w x).card ∨ 3≤(paletteAt G V w y).card := by
  obtain ⟨e,xe,ye⟩ : ∃ e, incident G x e ∧ incident G y e := by
    obtain ⟨e,h|h⟩ := link
    · exact ⟨e,.inl h.1.symm,.inr h.2.symm⟩
    · exact ⟨e,.inr h.2.symm,.inl h.1.symm⟩
  refine ⟨e,xe,ye,?_⟩
  by_contra! h
  apply no
  refine near G V E hv he x y e xe ye ?_
  intro c hc
  obtain ⟨w,eq,a,b⟩ := h c hc
  exact ⟨w,eq,by omega,by omega⟩

end MathPapers.Combinatorics.BKWContactStarFault
