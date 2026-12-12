import MathPapers.Combinatorics.BKWContactLast

namespace MathPapers.Combinatorics.BKWContactClean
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

theorem fixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1)
    (t) (ht : t∈(shoreSet s false).erase x ∨ t∈hard G s) :
    (star G t).card=maxDegree G ∧ (V.get t).toFinset.card=maxDegree G+2 ∧
      ∀ e, incident G t e → (E.get e).toFinset⊆(V.get t).toFinset := by
  have room := standard G s V hv
  have always (w) (ok : coloring G E w) : (paletteAt G V w t).card=2 :=
    le_antisymm (no_extra G s bp V E hv bad width num x hx low w ok t ht) (two G s V room w t)
  obtain ⟨le,sub⟩ := BKWFourBankPair.forced G s bp V E room he t always
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  have eq := always w ok
  unfold paletteAt at eq
  have := residual_count G V w t
  have := hv t
  have := degree_le_max G t
  exact ⟨by omega,le_antisymm le (hv t),sub⟩

theorem meet (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) (u v)
    (hu : u∈(shoreSet s false).erase x) (hv' : v∈(shoreSet s false).erase x) :
    ((V.get u).toFinset \ (V.get v).toFinset).card≤2 := by
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  let A := nbr G (hard G s) u
  let B := nbr G (hard G s) v
  have us : 2≤A.card := no_second G s bp V E hv bad width num x hx low w ok u hu
  have vs : 2≤B.card := no_second G s bp V E hv bad width num x hx low w ok v hv'
  have sub : A ∪ B⊆hard G s := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card sub
  have := card_union_add_card_inter A B
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<(A ∩ B).card)
  obtain ⟨a,b⟩ := mem_inter.mp ht
  have mem := (mem_filter.mp a).1
  obtain ⟨sat,sz,ct⟩ := fixed G s bp V E hv he bad width num x hx low t (.inr mem)
  have clean (i) (hi : i∈(shoreSet s false).erase x) : ¬leaks G V E i t := by
    rintro ⟨e,ie,te,c,ce,out⟩
    have hc := List.mem_toFinset.mpr ce
    exact out (mem_inter.mpr ⟨(fixed G s bp V E hv he bad width num x hx low i (.inl hi)).2.2 e ie hc,ct e te hc⟩)
  exact close_pair _ _ _ (covered G V E he u t (mem_filter.mp a).2 sat (clean u hu))
    (covered G V E he v t (mem_filter.mp b).2 sat (clean v hv'))
    (fixed G s bp V E hv he bad width num x hx low u (.inl hu)).2.1.le sz.le

end MathPapers.Combinatorics.BKWContactClean
