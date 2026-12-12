import MathPapers.Combinatorics.BKWContactStarSplit

namespace MathPapers.Combinatorics.BKWContactStarTree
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

theorem include_root (X Y : Nodes n) (V : Input n ℕ) (x)
    (room : X.card+Y.card<(V.get x).toFinset.card)
    (first : ∀ v∈Y, ((V.get x).toFinset \ (V.get v).toFinset).card≤1)
    (second : ∀ u∈X, ∃ v∈Y, ((V.get v).toFinset \ (V.get u).toFinset).card≤1) :
    ∃ c∈(V.get x).toFinset, ∀ u∈X, c∈(V.get u).toFinset := by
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
  refine ⟨c,(mem_sdiff.mp hc).1,fun u hu => ?_⟩
  refine Classical.byContradiction fun miss => ?_
  exact out (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hc,miss⟩⟩)


def close (V : Input n ℕ) (u v : Fin n) :=
  ((V.get u).toFinset \ (V.get v).toFinset).card≤1 ∧
  ((V.get v).toFinset \ (V.get u).toFinset).card≤1

theorem row_center (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x : Fin n)
    (clean : ∀ u∈(shoreSet s false).erase x, ∀ y∈hard G s, linked G u y → close V u y) : False := by
  let X := (shoreSet s false).erase x
  let H := hard G s
  have high := BKWSparseTailSmall.degree G s bp V E hv he bad width num
  have pick (y) (hy : y∈H) : ∃ v∈X, linked G v y := by
    have big := many G s bp y hy
    obtain ⟨v,hv'⟩ := card_pos.mp (show 0<((nbr G (shoreSet s false) y).erase x).card by
      have := pred_card_le_card_erase (s:=nbr G (shoreSet s false) y) (a:=x); omega)
    obtain ⟨ne,mem⟩ := mem_erase.mp hv'
    obtain ⟨left,ln⟩ := mem_filter.mp mem
    exact ⟨v,mem_erase.mpr ⟨ne,left⟩,BKWSparseTailWitness.swap G _ _ ln⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<H.card from num.symm ▸ (by decide : 0<3))
  obtain ⟨u,hu,_⟩ := pick i hi
  have deg (v) (h : v∈X) := BKWContact.necessary G s bp V E hv he bad width num v (mem_of_mem_erase h)
  let A := nbr G H u
  have us : 2≤A.card := deg u hu
  have sub : A⊆H := filter_subset _ _
  have small : (H \ A).card≤1 := by rw [card_sdiff sub]; unfold H; omega
  obtain ⟨v,hv',all⟩ : ∃ v∈X, ∀ y∈H, linked G u y ∨ linked G v y := by
    by_cases empty : H \ A=∅
    · exact ⟨u,hu,fun y hy => .inl (mem_filter.mp (sdiff_eq_empty_iff_subset.mp empty hy)).2⟩
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨v,p,q⟩ := pick z (mem_sdiff.mp hz).1
    refine ⟨v,p,fun y hy => ?_⟩
    by_cases a : y∈A
    · exact .inl (mem_filter.mp a).2
    have eq := card_le_one_iff.mp small (mem_sdiff.mpr ⟨hy,a⟩) hz
    exact .inr (eq.symm ▸ q)
  let B := nbr G H v
  have vs : 2≤B.card := deg v hv'
  have cap : (A ∪ B).card≤3 := (card_le_card (union_subset sub (filter_subset _ _))).trans num.le
  have := card_union_add_card_inter A B
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<(A ∩ B).card)
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have hz' := (mem_filter.mp a).1
  have room : H.card+({u,v} : Nodes n).card<(V.get z).toFinset.card := by
    have := hv z
    have : ({u,v} : Nodes n).card≤2 := Finset.card_le_two
    unfold H; omega
  have first (w) (hw : w∈({u,v} : Nodes n)) : ((V.get z).toFinset \ (V.get w).toFinset).card≤1 := by
    rcases mem_insert.mp hw with e|e
    · rw [e]; exact (clean u hu z hz' (mem_filter.mp a).2).2
    rw [mem_singleton.mp e]; exact (clean v hv' z hz' (mem_filter.mp b).2).2
  have second (y) (hy : y∈H) : ∃ w∈({u,v} : Nodes n), ((V.get w).toFinset \ (V.get y).toFinset).card≤1 := by
    rcases all y hy with p|p
    · exact ⟨u,by simp,(clean u hu y hy p).1⟩
    · exact ⟨v,by simp,(clean v hv' y hy p).1⟩
  obtain ⟨c,_,inside⟩ := include_root H _ V z room first second
  exact bad (BKWFourDisjointShared.common G s bp V E hv he c inside)

end MathPapers.Combinatorics.BKWContactStarTree
