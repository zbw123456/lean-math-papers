import MathPapers.Combinatorics.BKWTripleContactTwin

namespace MathPapers.Combinatorics.BKWTripleContact
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap
open BKWTripleContactCross
open BKWTripleContactRows
open BKWTripleContactFlags
open BKWTripleContactColumn BKWThreeFullGrid
open BKWTripleContactTwo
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
open BKWTripleContactEmbed
open BKWTripleContactTwin

theorem three (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    3≤(completeRows G s).card := by
  obtain ⟨w,ok,x,hx,low,i,hi,h⟩ := BKWContactStarMatch.mark G s bp V E hv he bad width num
  obtain ⟨_,full⟩ := BKWContactStar.full_contact G s bp V E hv bad width num w ok x hx low i
    (mem_union.mp hi) h
  rcases mem_union.mp hi with a|a
  · rw [twin G s bp V E hv bad width num w ok x hx low i a h]
    decide
  obtain ⟨z,t,shape,yz,yt,zt⟩ := labels _ num i a
  have g := BKWTripleContactEmbed.grid G s bp V E hv bad w ok i z t shape yz yt zt
  have two' := two G s V (standard G s V hv) w
  obtain ⟨⟨j,hj,k,hk,jx,kx,jk,fj,fk⟩,_⟩ := BKWTripleContactColumn.enough G i z t _ _ _ _ _ x
    width hx two' low h (two' z) (two' t) g
  have mx : x∈completeRows G s := mem_filter.mpr ⟨hx,full⟩
  have mj := BKWTripleContactEmbed.member G s j i z t hj shape fj
  have mk := BKWTripleContactEmbed.member G s k i z t hk shape fk
  have sub : ({x,j,k} : Nodes n)⊆completeRows G s := by simp [insert_subset_iff,mx,mj,mk]
  simpa [jx.symm,kx.symm,jk] using card_le_card sub

theorem eleven (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    11≤∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card := by
  let X := shoreSet s false
  let Y := completeRows G s
  let d (x) := (nbr G (hard G s) x).card
  have sub : Y⊆X := filter_subset _ _
  have low : 3≤Y.card := three G s bp V E hv he bad width num
  have count : (X \ Y).card+Y.card=4 := by rw [card_sdiff sub]; have := card_le_card sub; unfold X at *; omega
  have a : (∑ _ ∈ X \ Y, 2)≤∑ x ∈ X \ Y, d x :=
    sum_le_sum fun u hu => BKWContact.necessary G s bp V E hv he bad width num u (mem_sdiff.mp hu).1
  have b : (∑ _ ∈ Y, 3)≤∑ x ∈ Y, d x :=
    sum_le_sum fun u hu => by unfold d; rw [(mem_filter.mp hu).2,num]
  have k := Nat.add_le_add a b
  rw [sum_sdiff sub] at k
  simp at k
  change 11≤∑ x ∈ X, d x
  omega

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : (completeRows G s).card≤2 ∨ (∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card)≤10) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  have := three G s bp V E hv he bad width num
  have := eleven G s bp V E hv he bad width num
  omega

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : (completeRows G s).card≤2 ∨ (∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card)≤10) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact BKWTripleContact.local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num h


end MathPapers.Combinatorics.BKWTripleContact
