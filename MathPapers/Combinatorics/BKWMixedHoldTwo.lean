import MathPapers.Combinatorics.BKWMixedHoldFour

namespace MathPapers.Combinatorics.BKWMixedHoldTwo
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}

open BKWMixedHoldLate
theorem two (h : Setting G b) (i : Idx G b) (u : (pairs G b).card = 2)
    (small : (rest h).card ≤ 2) : Flexible h i := by
  intro P room r
  have earlySize (a) : ((nearZ h a).erase i).card ≤ 1 := by
    have sub : (nearZ h a).erase i ⊆ univ.erase i := erase_subset_erase _ (subset_univ _)
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_univ i),card_univ] at le
    simpa [Idx,u] using le
  have lateSize (a) (ha : a ∈ rest h) : (nearHigh h a).card ≤ 1 := by
    have sub : nearHigh h a ⊆ (rest h).erase a := by
      intro c hc
      obtain ⟨q,r⟩ := mem_filter.mp hc
      exact mem_erase.mpr ⟨by rintro rfl; exact BKWVertexGraph.no_self G _ r,q⟩
    have t := card_le_card sub
    rw [card_erase_of_mem ha] at t
    omega
  have early (a) : ∃ t : ℕ, a ∈ rest h → b a = false → t ∈ P (.inl a) ∧
      ∀ j, j ≠ i → linked G a (z h j) → t ≠ r j := by
    by_cases q : a ∈ rest h ∧ b a = false
    · obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card
        (show (((nearZ h a).erase i).image r).card < (P (.inl a)).card from
          lt_of_le_of_lt (card_image_le.trans (earlySize a)) (room a q.1))
      exact ⟨t,fun _ _ => ⟨ht,fun j k l eq =>
        out (mem_image.mpr ⟨j,mem_erase.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,l⟩⟩,eq.symm⟩)⟩⟩
    exact ⟨0,fun p a => (q ⟨p,a⟩).elim⟩
  choose L hl using early
  have late (a) : ∃ t : ℕ, a ∈ rest h → b a = true → t ∈ P (.inl a) ∧
      ∀ c ∈ rest h, linked G a c → t ≠ L c := by
    by_cases q : a ∈ rest h ∧ b a = true
    · obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card
        (show ((nearHigh h a).image L).card < (P (.inl a)).card from
          lt_of_le_of_lt (card_image_le.trans (lateSize a q.1)) (room a q.1))
      exact ⟨t,fun _ _ => ⟨ht,fun c p l eq => out (mem_image.mpr ⟨c,mem_filter.mpr ⟨p,l⟩,eq.symm⟩)⟩⟩
    exact ⟨0,fun p a => (q ⟨p,a⟩).elim⟩
  choose R hr using late
  let C (a) := if b a then R a else L a
  refine ⟨C,?_,?_,?_⟩
  · intro a ha
    cases t : b a
    · simpa [C,t] using (hl a ha t).1
    · simpa [C,t] using (hr a ha t).1
  · intro a ha c hc q
    have neq := h.side _ (mem_univ _) _ (mem_univ _) q
    cases s : b a <;> cases t : b c
    · exact (neq (s.trans t.symm)).elim
    · simpa [C,s,t] using ((hr c hc t).2 a ha (swap G q)).symm
    · simpa [C,s,t] using (hr a ha s).2 c hc q
    · exact (neq (s.trans t.symm)).elim
  · intro a ha j k q
    have neq := h.side _ (mem_univ _) _ (mem_univ _) q
    have t : b a = false := by
      rw [(colors h j).2.2.1] at neq
      cases s : b a <;> simp [s] at neq ⊢
    simpa [C,t] using (hl a ha t).2 j k q

end MathPapers.Combinatorics.BKWMixedHoldTwo
