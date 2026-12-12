import MathPapers.Combinatorics.BKWContactClean

namespace MathPapers.Combinatorics.BKWContact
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

theorem shared (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) :
    ∃ c, ∀ u∈(shoreSet s false).erase x, c∈(V.get u).toFinset := by
  let X := (shoreSet s false).erase x
  have size : X.card=3 := by unfold X; rw [card_erase_of_mem hx,width]
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<X.card)
  let P := (V.get u).toFinset
  let gap (v) := P \ (V.get v).toFinset
  have cap : ((X.erase u).biUnion gap).card≤4 := calc
    _ ≤ ∑ v ∈ X.erase u, (gap v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X.erase u, 2 := sum_le_sum (fun v h =>
      BKWContactClean.meet G s bp V E hv he bad width num x hx low u v hu (mem_erase.mp h).2)
    _ = _ := by simp [card_erase_of_mem hu,size]
  have high := BKWSparseTailSmall.degree G s bp V E hv he bad width num
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (by have := hv u; unfold P; omega : ((X.erase u).biUnion gap).card<P.card)
  refine ⟨c,fun v hv' => ?_⟩
  by_cases ne : v=u
  · subst v; exact hc
  refine Classical.byContradiction fun miss => ?_
  exact out (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,hv'⟩,mem_sdiff.mpr ⟨hc,miss⟩⟩)

theorem necessary (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈shoreSet s false) :
    2≤(nbr G (hard G s) x).card := by
  classical
  by_contra! h
  have low : (nbr G (hard G s) x).card≤1 := by omega
  obtain ⟨c,hit⟩ := BKWContact.shared G s bp V E hv he bad width num x hx low
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  have room := standard G s V hv
  have all (y) : ((paletteAt G V w y).erase c).Nonempty :=
    card_pos.mp (by have := pred_card_le_card_erase (s:=paletteAt G V w y) (a:=c)
                    have := two G s V room w y
                    omega)
  choose f pick using all
  obtain ⟨u,hu,block⟩ := blocker G s bp V E room bad w ok f (fun y _ => (mem_erase.mp (pick y)).2)
  have size := must_block G s V hv w f u block
  have ne : u≠x := fun e => by subst u; omega
  have mem := reserve G V w c avoid u (hit u (mem_erase.mpr ⟨ne,hu⟩))
  obtain ⟨y,_,eq⟩ := mem_image.mp (block mem)
  exact (mem_erase.mp (pick y)).1 eq

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  have := necessary G s bp V E hv he bad width num x hx
  omega

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact BKWContact.local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num x hx low

end MathPapers.Combinatorics.BKWContact
