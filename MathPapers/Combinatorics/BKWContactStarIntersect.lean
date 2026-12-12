import MathPapers.Combinatorics.BKWContactStarFault

namespace MathPapers.Combinatorics.BKWContactStarIntersect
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
open BKWContactStarFault

theorem fixed_size (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4)
    (y z t) (shape : hard G s={y,z,t}) (yz : y≠z) (yt : y≠t) (zt : z≠t)
    (dj : Disjoint (nbr G (shoreSet s false) z) (nbr G (shoreSet s false) t))
    (w) (ok : coloring G E w) (i) (hi : i∈shoreSet s false ∨ i∈hard G s) :
    (paletteAt G V w i).card≤2 := by
  obtain ⟨a,b,eq⟩ := BKWContactStarSplit.cover G s bp width z t (by simp [shape]) (by simp [shape]) dj
  obtain ⟨p,q,r,k⟩ := both _ _ (paletteAt G V w) y z t a b (two G s V (standard G s V hv) w)
    (blocked G s bp V E hv bad width y z t shape yz yt zt dj w ok)
  rcases hi with h|h
  · rw [eq] at k
    exact k i h
  rw [shape] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with e|e|e <;> subst i
  · exact p.le
  · exact q.le
  · exact r.le

theorem overlap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (z t) (hz : z∈hard G s) (ht : t∈hard G s) (zt : z≠t) :
    ∃ x∈shoreSet s false, linked G x z ∧ linked G x t := by
  by_contra! h
  have dj : Disjoint (nbr G (shoreSet s false) z) (nbr G (shoreSet s false) t) := by
    refine disjoint_left.mpr fun x a b => ?_
    exact h x (mem_filter.mp a).1 (BKWSparseTailWitness.swap G _ _ (mem_filter.mp a).2)
      (BKWSparseTailWitness.swap G _ _ (mem_filter.mp b).2)
  have inc : ({z,t} : Nodes n)⊆hard G s := by
    intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
  have size : (hard G s \ {z,t}).card=1 := by rw [card_sdiff inc,num]; simp [zt]
  obtain ⟨y,eq⟩ := card_eq_one.mp size
  have shape : hard G s={y,z,t} := by rw [insert_eq y,←eq,sdiff_union_of_subset inc]
  have no := (mem_sdiff.mp (show y∈hard G s \ {z,t} by simp [eq])).2
  simp at no
  refine row_center G s bp V E hv he bad width num z ?_
  intro u hu v hv' link
  by_contra not_close
  obtain ⟨e,_,_,c,hc,fail⟩ := far G V E hv he u v link not_close
  obtain ⟨w,ok,ec⟩ := BKWThreeBankForce.force G s bp E he e c hc
  have cap := fixed_size G s bp V E hv bad width y z t shape no.1 no.2 zt dj w ok
  have := cap u (.inl (mem_of_mem_erase hu))
  have := cap v (.inr hv')
  have := fail w ec
  omega

theorem col_center (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (y) (hy : y∈hard G s)
    (clean : ∀ u∈shoreSet s false, ∀ z∈(hard G s).erase y, linked G u z → BKWContactStarTree.close V u z) : False := by
  let X := shoreSet s false
  let Y := (hard G s).erase y
  have size : Y.card=2 := by unfold Y; rw [card_erase_of_mem hy,num]
  obtain ⟨z,t,zt,eq⟩ := card_eq_two.mp size
  have mz : z∈Y := by simp [eq]
  have mt : t∈Y := by simp [eq]
  obtain ⟨x,hx,p,q⟩ := BKWContactStarIntersect.overlap G s bp V E hv he bad width num
    z t (mem_of_mem_erase mz) (mem_of_mem_erase mt) zt
  have high := BKWSparseTailSmall.degree G s bp V E hv he bad width num
  have room : (X.erase x).card+Y.card<(V.get x).toFinset.card := by
    have := hv x
    unfold X
    rw [card_erase_of_mem hx,width]
    omega
  have first (v) (hv' : v∈Y) : ((V.get x).toFinset \ (V.get v).toFinset).card≤1 := by
    rw [eq] at hv'
    rcases mem_insert.mp hv' with e|e
    · rw [e]; exact (clean x hx z mz p).1
    rw [mem_singleton.mp e]; exact (clean x hx t mt q).1
  have second (u) (hu : u∈X.erase x) : ∃ v∈Y, ((V.get v).toFinset \ (V.get u).toFinset).card≤1 := by
    have mem := mem_of_mem_erase hu
    have deg := BKWContact.necessary G s bp V E hv he bad width num u mem
    obtain ⟨v,hv'⟩ := card_pos.mp (show 0<((nbr G (hard G s) u).erase y).card by
      have := pred_card_le_card_erase (s:=nbr G (hard G s) u) (a:=y); omega)
    obtain ⟨h,link⟩ := mem_filter.mp (mem_of_mem_erase hv')
    have hit : v∈Y := mem_erase.mpr ⟨(mem_erase.mp hv').1,h⟩
    exact ⟨v,hit,(clean u mem v hit link).2⟩
  obtain ⟨c,hc,inside⟩ := include_root _ _ V x room first second
  apply bad
  refine BKWThreeBankCommon.common G s bp V E hv he c ?_
  intro u hu
  apply List.mem_toFinset.mp
  by_cases same : u=x
  · subst u; exact hc
  exact inside u (mem_erase.mpr ⟨same,hu⟩)

end MathPapers.Combinatorics.BKWContactStarIntersect
