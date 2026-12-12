import MathPapers.Combinatorics.BKWContactStarWing

namespace MathPapers.Combinatorics.BKWContactStarSplit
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

theorem many (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z) (hz : z∈hard G s) : 2≤(nbr G (shoreSet s false) z).card := by
  obtain ⟨mem,h⟩ := mem_filter.mp hz
  have := degree_le_max G z
  have sub : nbr G univ z⊆nbr G (shoreSet s false) z := fun x hx =>
    mem_filter.mpr ⟨BKWThreeBankVolume.sub G s bp z (mem_filter.mp mem).2 hx,(mem_filter.mp hx).2⟩
  have := card_le_card sub
  omega

theorem cover (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4)
    (z t) (hz : z∈hard G s) (ht : t∈hard G s)
    (dj : Disjoint (nbr G (shoreSet s false) z) (nbr G (shoreSet s false) t)) :
    (nbr G (shoreSet s false) z).card=2 ∧ (nbr G (shoreSet s false) t).card=2 ∧
    nbr G (shoreSet s false) z ∪ nbr G (shoreSet s false) t=shoreSet s false := by
  have a := many G s bp z hz
  have b := many G s bp t ht
  have sub : nbr G (shoreSet s false) z ∪ nbr G (shoreSet s false) t⊆shoreSet s false :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card sub
  have := card_union_of_disjoint dj
  exact ⟨by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem blocked (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4)
    (y z t) (shape : hard G s={y,z,t}) (yz : y≠z) (yt : y≠t) (zt : z≠t)
    (dj : Disjoint (nbr G (shoreSet s false) z) (nbr G (shoreSet s false) t))
    (w) (ok : coloring G E w) (c) (hc : c∈paletteAt G V w y) :
    fails (nbr G (shoreSet s false) z) (paletteAt G V w) (paletteAt G V w z) c ∨
    fails (nbr G (shoreSet s false) t) (paletteAt G V w) (paletteAt G V w t) c := by
  obtain ⟨_,_,union⟩ := cover G s bp width z t (by simp [shape]) (by simp [shape]) dj
  unfold fails
  by_contra! h
  obtain ⟨⟨a,ma,out⟩,⟨b,mb,miss⟩⟩ := h
  let f (i) := if i=y then c else if i=z then a else b
  have pick (i) (hi : i∈hard G s) : f i∈paletteAt G V w i := by
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with e|e|e <;> subst i
    · simpa [f] using hc
    · simpa [f,yz.symm] using ma
    · simpa [f,yt.symm,zt.symm] using mb
  obtain ⟨x,hx,sub⟩ := blocker G s bp V E (standard G s V hv) bad w ok f pick
  have test (u) (hu : linked G x u) : x∈nbr G (shoreSet s false) u :=
    mem_filter.mpr ⟨hx,BKWSparseTailWitness.swap G _ _ hu⟩
  have mem := mem_union.mp (show x∈nbr G (shoreSet s false) z ∪ nbr G (shoreSet s false) t by
    rw [union]; exact hx)
  rcases mem with p|p
  · apply out x p
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hd)
    obtain ⟨hH,link⟩ := mem_filter.mp hi
    rw [shape] at hH
    simp only [mem_insert,mem_singleton] at hH
    rcases hH with e|e|e <;> subst i
    · simp [f]
    · simp [f,yz.symm]
    · exact (disjoint_left.mp dj p (test t link)).elim
  · apply miss x p
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hd)
    obtain ⟨hH,link⟩ := mem_filter.mp hi
    rw [shape] at hH
    simp only [mem_insert,mem_singleton] at hH
    rcases hH with e|e|e <;> subst i
    · simp [f]
    · exact (disjoint_left.mp dj (test z link) p).elim
    · simp [f,yt.symm,zt.symm]

end MathPapers.Combinatorics.BKWContactStarSplit
