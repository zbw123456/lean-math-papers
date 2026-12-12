import MathPapers.Combinatorics.BKWTripleContactEmbed

namespace MathPapers.Combinatorics.BKWTripleContactTwin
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

theorem meets (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈shoreSet s false)
    (large : 3≤(paletteAt G V w x).card) :
    ∃ y z t c, hard G s={y,z,t} ∧ y≠z ∧ y≠t ∧ z≠t ∧ c∈paletteAt G V w y ∧ c∈paletteAt G V w z := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(hard G s).card by omega)
  obtain ⟨z,t,shape,yz,yt,zt⟩ := labels _ num y hy
  let R := paletteAt G V w
  have room := two G s V (standard G s V hv) w
  by_cases dj : Disjoint (R z) (R t)
  · have g := BKWTripleContactEmbed.grid G s bp V E hv bad w ok y z t shape yz yt zt
    have meet := BKWTripleContactOverlap.shared _ R _ _ _ x width hx room large
      (room y) (room z) (room t) (projection _ _ _ _ _ _ _ _ _ g) dj
    rcases meet with ⟨c,mz,my⟩|⟨c,mt,my⟩
    · exact ⟨y,z,t,c,shape,yz,yt,zt,my,mz⟩
    · exact ⟨y,t,z,c,by rw [shape,pair_comm z t],yt,yz,zt.symm,my,mt⟩
  obtain ⟨c,mz,mt⟩ := not_disjoint_iff.mp dj
  exact ⟨z,t,y,c,by rw [shape,insert_comm y z,pair_comm y t],zt,yz.symm,yt.symm,mz,mt⟩

theorem twin (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈shoreSet s false)
    (large : 3≤(paletteAt G V w x).card)
    (u) (hu : u∈(shoreSet s false).erase x) (big : 3≤(paletteAt G V w u).card) :
    (completeRows G s).card=4 := by
  let R := paletteAt G V w
  let X := shoreSet s false
  have sub : tightRows X R⊆(X.erase x).erase u := by
    intro v hv'
    obtain ⟨mem,few⟩ := mem_filter.mp hv'
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem⟩⟩
    · rintro rfl; exact (by omega : ¬3≤2) (big.trans few)
    · rintro rfl; exact (by omega : ¬3≤2) (large.trans few)
  have size := card_le_card sub
  unfold X at size
  rw [card_erase_of_mem hu,card_erase_of_mem hx,width] at size
  obtain ⟨y,z,t,c,shape,yz,yt,zt,ca,cb⟩ := meets G s bp V E hv bad width num w ok x hx large
  have g := BKWTripleContactEmbed.grid G s bp V E hv bad w ok y z t shape yz yt zt
  have room := two G s V (standard G s V hv) w
  have eq : completeRows G s=shoreSet s false := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro v hv'
    by_cases h : v∈tightRows X R
    · exact BKWTripleContactEmbed.member G s v y z t hv' shape
        (tight_full G y z t X R _ _ _ width room size (room y) (room z) (room t) g c ca cb v h)
    have three : 3≤(R v).card := by
      by_contra! p
      exact h (mem_filter.mpr ⟨hv',by omega⟩)
    refine mem_filter.mpr ⟨hv',?_⟩
    by_cases e : v=x
    · subst v
      exact (BKWContactStar.full_contact G s bp V E hv bad width num w ok x hx large u (.inl hu) big).2
    exact (BKWContactStar.full_contact G s bp V E hv bad width num w ok v hv' three x
      (.inl (mem_erase.mpr ⟨Ne.symm e,hx⟩)) large).2
  rw [eq,width]

end MathPapers.Combinatorics.BKWTripleContactTwin
