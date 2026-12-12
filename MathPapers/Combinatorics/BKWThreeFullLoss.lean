import MathPapers.Combinatorics.BKWThreeFullTwin

namespace MathPapers.Combinatorics.BKWThreeFullLoss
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
open BKWThreeFullTwin

theorem common_after_losses (X Y : Nodes n) (V : Input n ℕ) (x)
    (room : X.card+Y.card<(V.get x).toFinset.card)
    (first : ∀ v∈Y, ((V.get x).toFinset \ (V.get v).toFinset).card≤1)
    (second : ∀ u∈X, ∃ v∈Y, ((V.get v).toFinset \ (V.get u).toFinset).card≤1) :
    ∃ c, ∀ u∈X, c∈(V.get u).toFinset := by
  let L := Y.biUnion fun v => (V.get x).toFinset \ (V.get v).toFinset
  let P := (V.get x).toFinset \ L
  have cap : L.card≤Y.card := calc
    _ ≤ ∑ v ∈ Y, ((V.get x).toFinset \ (V.get v).toFinset).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Y, 1 := sum_le_sum first
    _ = _ := by simp
  have size : X.card<P.card := by
    have := le_card_sdiff L (V.get x).toFinset
    unfold P
    omega
  let loss (u) := P \ (V.get u).toFinset
  have tiny (u) (hu : u∈X) : (loss u).card≤1 := by
    obtain ⟨v,hv,b⟩ := second u hu
    refine le_trans (card_le_card ?_) b
    intro c hc
    obtain ⟨p,q⟩ := mem_sdiff.mp hc
    refine mem_sdiff.mpr ⟨?_,q⟩
    refine Classical.byContradiction fun miss => ?_
    exact (mem_sdiff.mp p).2 (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,miss⟩⟩)
  have last : (X.biUnion loss).card≤X.card := calc
    _ ≤ ∑ u ∈ X, (loss u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X, 1 := sum_le_sum tiny
    _ = _ := by simp
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card (last.trans_lt size)
  refine ⟨c,fun u hu => ?_⟩
  refine Classical.byContradiction fun miss => ?_
  exact out (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hc,miss⟩⟩)

theorem final_loss (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (y) (hy : y∈hard G s) (ly : leaks G V E x y) : False := by
  obtain ⟨tight,deg,size,adj⟩ := BKWFourMixed.profile G s bp V E hv he bad width num x hx
  have high := enough G s num x deg adj
  let X := (shoreSet s false).erase x
  let Y := (hard G s).erase y
  have room : X.card+Y.card<(V.get x).toFinset.card := by
    unfold X Y
    rw [card_erase_of_mem (mem_sdiff.mp hx).1,width,card_erase_of_mem hy,num]
    omega
  have first (v) (hv' : v∈Y) : ((V.get x).toFinset \ (V.get v).toFinset).card≤1 := by
    have mem : v∈hard G s := mem_of_mem_erase hv'
    have sat := (saturated G s V (standard G s V hv) v (tight ▸ mem)).1
    have link := (mem_filter.mp (show v∈nbr G (hard G s) x by rw [adj]; exact mem)).2
    have := covered G V E he x v link sat (at_most_one G s bp V E hv he bad width num x hx y hy ly v hv')
    have := card_sdiff_add_card_inter (V.get x).toFinset (V.get v).toFinset
    omega
  have second (u) (hu : u∈X) : ∃ v∈Y, ((V.get v).toFinset \ (V.get u).toFinset).card≤1 := by
    obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
    have many := row_degree G s bp V E hv bad width num w ok x hx u hu
    obtain ⟨v,hv'⟩ := card_pos.mp (show 0<((nbr G (hard G s) u).erase y).card by
      have := pred_card_le_card_erase (s:=nbr G (hard G s) u) (a:=y); omega)
    obtain ⟨mem,link⟩ := mem_filter.mp (mem_of_mem_erase hv')
    have vy : v∈Y := mem_erase.mpr ⟨(mem_erase.mp hv').1,mem⟩
    refine ⟨v,vy,?_⟩
    obtain ⟨sat,sz⟩ := saturated G s V (standard G s V hv) v (tight ▸ mem)
    have big := covered G V E he u v link sat ((wall G s bp V E hv he bad width num x hx y hy ly u hu).2 v vy)
    rw [inter_comm] at big
    have := card_sdiff_add_card_inter (V.get v).toFinset (V.get u).toFinset
    omega
  obtain ⟨c,hits⟩ := common_after_losses X Y V x room first second
  exact no_common G s bp V E hv he bad num x hx c hits

end MathPapers.Combinatorics.BKWThreeFullLoss
