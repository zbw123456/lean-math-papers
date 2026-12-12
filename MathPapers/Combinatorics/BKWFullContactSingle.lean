import MathPapers.Combinatorics.BKWTripleContact

namespace MathPapers.Combinatorics.BKWFullContactSingle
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
open BKWTripleContactEmbed BKWTripleContactTwin BKWContactStarTree BKWContactStarFault

theorem linked_elsewhere (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (r) (hr : r∈shoreSet s false) (miss : ¬linked G r y)
    (x) (hx : x∈shoreSet s false) (v) (hv' : v∈(hard G s).erase y) : linked G x v := by
  let X := shoreSet s false
  have large := BKWTripleContact.three G s bp V E hv he bad width num
  have out : r∉completeRows G s := by
    intro hit
    exact miss (mem_filter.mp (show y∈nbr G (hard G s) r by rw [(mem_filter.mp hit).2]; exact hy)).2
  have eq : completeRows G s=X.erase r := by
    refine eq_of_subset_of_card_le (fun u hu => mem_erase.mpr
      ⟨fun p => out (p ▸ hu),(mem_filter.mp hu).1⟩) ?_
    unfold X
    rw [card_erase_of_mem hr,width]
    exact large
  by_cases ne : x=r
  · subst x
    have low := BKWContact.necessary G s bp V E hv he bad width num r hr
    have sub : nbr G (hard G s) r⊆(hard G s).erase y := by
      intro i hi
      obtain ⟨mem,link⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun e => miss (e ▸ link),mem⟩
    have p := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hy,num]; exact low)
    exact (mem_filter.mp (show v∈nbr G (hard G s) r by rw [p]; exact hv')).2
  have inX : x∈completeRows G s := by rw [eq]; exact mem_erase.mpr ⟨ne,hx⟩
  exact (mem_filter.mp (show v∈nbr G (hard G s) x by rw [(mem_filter.mp inX).2]; exact mem_of_mem_erase hv')).2

theorem single (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (y) (hy : y∈hard G s) (r) (hr : r∈shoreSet s false) (miss : ¬linked G r y)
    (w) (ok : coloring G E w) (x) (hx : x∈shoreSet s false) (big : 3≤(paletteAt G V w x).card)
    (i) (hi : i∈(shoreSet s false).erase x ∪ (hard G s).erase y) :
    (paletteAt G V w i).card≤2 := by
  by_contra! h
  rcases mem_union.mp hi with a|a
  · have eq := twin G s bp V E hv bad width num w ok x hx big i a h
    have sub : completeRows G s⊆shoreSet s false := filter_subset _ _
    have same := eq_of_subset_of_card_le sub (eq.symm ▸ width.le)
    have mem : r∈completeRows G s := by rw [same]; exact hr
    exact miss (mem_filter.mp (show y∈nbr G (hard G s) r by rw [(mem_filter.mp mem).2]; exact hy)).2
  obtain ⟨ne,mem⟩ := mem_erase.mp a
  obtain ⟨z,t,shape,iz,it,zt⟩ := labels _ num i mem
  have g := BKWTripleContactEmbed.grid G s bp V E hv bad w ok i z t shape iz it zt
  have two' := two G s V (standard G s V hv) w
  have all := (BKWTripleContactColumn.enough G i z t _ _ _ _ _ x
    width hx two' big h (two' z) (two' t) g).2
  by_cases same : r=x
  · subst r
    have eq := (BKWContactStar.full_contact G s bp V E hv bad width num w ok x hx big i (.inr mem) h).2
    exact miss (mem_filter.mp (show y∈nbr G (hard G s) x by rw [eq]; exact hy)).2
  have link := all r hr same
  rw [shape] at hy
  simp only [mem_insert,mem_singleton,Ne.symm ne,false_or] at hy
  exact miss (hy.elim (fun p => p.symm ▸ link.1) (fun p => p.symm ▸ link.2))

end MathPapers.Combinatorics.BKWFullContactSingle
