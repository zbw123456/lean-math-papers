import MathPapers.Combinatorics.BKWMixedCubeResult

namespace MathPapers.Combinatorics.BKWMixedHoldArm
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

theorem left_size (h : Setting G b) (i : Idx G b) : (leftArm h i).card = 2 := by
  unfold leftArm arm
  have he : e h i ∈ BKWCut.star G (z h i) :=
    mem_filter.mpr ⟨mem_univ _,(first h i).2.2.2.2.2⟩
  rw [card_erase_of_mem he]
  change d G (z h i) - 1 = 2
  rw [(degrees h i).2.2.1]

theorem right_size (h : Setting G b) (i : Idx G b) : (rightArm h i).card = 2 := by
  unfold rightArm arm
  have he : f h i ∈ BKWCut.star G (w h i) :=
    mem_filter.mpr ⟨mem_univ _,(second h i).2.2.2.2.2⟩
  rw [card_erase_of_mem he]
  change d G (w h i) - 1 = 2
  rw [(degrees h i).2.2.2]

theorem out_left (h : Setting G b) (i : Idx G b) {k} (p : k ∈ leftArm h i) :
    Sum.inr k ∈ base h := by
  have hit := (mem_filter.mp (mem_of_mem_erase p)).2
  have out : Sum.inr k ∉ region h := by
    intro q
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp q
    have eq := point_unique h (i := i) (by simp [points]) (row_points h (inr_mem_disjSum.mp hj) hit)
    subst j
    have mem := inr_mem_disjSum.mp hj
    simp only [band,mem_insert,mem_bundle] at mem
    rcases mem with m|rfl|u
    · exact (mem_erase.mp p).1 m
    · exact (other h i).1 hit
    exact far_center G ⟨b,h.side⟩ (first h i)
      (shared_link G (first h i).2.2.1 u.2 hit)
  simp [BKWMixedTightRoom.base,edges,out]

theorem out_right (h : Setting G b) (i : Idx G b) {k} (p : k ∈ rightArm h i) :
    Sum.inr k ∈ base h := by
  have hit := (mem_filter.mp (mem_of_mem_erase p)).2
  have out : Sum.inr k ∉ region h := by
    intro q
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp q
    have eq := point_unique h (i := i) (by simp [points]) (row_points h (inr_mem_disjSum.mp hj) hit)
    subst j
    have mem := inr_mem_disjSum.mp hj
    simp only [band,mem_insert,mem_bundle] at mem
    rcases mem with rfl|m|u
    · exact (other h i).2 hit
    · exact (mem_erase.mp p).1 m
    exact far_center G ⟨b,h.side⟩ (second h i)
      (shared_link G (second h i).2.2.1 u.1 hit)
  simp [BKWMixedTightRoom.base,edges,out]

theorem fixed_rows (h : Setting G b) (i : Idx G b) {k} :
    Sum.inr k ∈ arms h i ↔ k ∈ leftArm h i ∨ k ∈ rightArm h i := by
  rw [arms,mem_sdiff,BKWSevenBatch.mem_tags]
  constructor
  · intro p
    have a := active h i p.1
    have q : ¬ (¬ incident G (z h i) k ∧ ¬ incident G (w h i) k) :=
      fun r => p.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,p.1⟩,r⟩)
    by_cases t : incident G (z h i) k
    · exact .inl (mem_erase.mpr ⟨by rintro rfl; exact a.1 (first h i).2.2.2.2.1,
        mem_filter.mpr ⟨mem_univ _,t⟩⟩)
    exact .inr (mem_erase.mpr ⟨by rintro rfl; exact a.2 (second h i).2.2.2.2.1,
      mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun nt => q ⟨t,nt⟩⟩⟩)
  · rintro (p|p)
    · exact ⟨out_left h i p,fun k => (mem_filter.mp k).2.1 (mem_filter.mp (mem_of_mem_erase p)).2⟩
    exact ⟨out_right h i p,fun k => (mem_filter.mp k).2.2 (mem_filter.mp (mem_of_mem_erase p)).2⟩

theorem crossing (h : Setting G b) (i : Idx G b) {k l} (p : k ∈ leftArm h i)
    (q : l ∈ rightArm h i) {a} (r : incident G a k) (s : incident G a l) :
    a = z h i ∨ a = w h i := by
  have zk := (mem_filter.mp (mem_of_mem_erase p)).2
  have wl := (mem_filter.mp (mem_of_mem_erase q)).2
  by_contra! no
  have d := h.side _ (mem_univ _) _ (mem_univ _) (shared_link G no.1 r zk)
  have u := h.side _ (mem_univ _) _ (mem_univ _) (shared_link G no.2 s wl)
  rw [(colors h i).2.2.1] at d
  rw [(colors h i).2.2.2] at u
  cases t : b a <;> simp [t] at d u

theorem overlap (h : Setting G b) (i : Idx G b) : (leftArm h i ∩ rightArm h i).card ≤ 1 := by
  apply card_le_one.mpr
  intro k hk l hl
  have one {j} (p : j ∈ leftArm h i ∩ rightArm h i) : j ∈ bundle G (z h i) (w h i) :=
    (mem_bundle G).mpr ⟨(mem_filter.mp (mem_of_mem_erase (mem_inter.mp p).1)).2,
      (mem_filter.mp (mem_of_mem_erase (mem_inter.mp p).2)).2⟩
  exact card_le_one.mp ((h.sep _ _ _ _ (first h i)).2 _ (zw h i i)) k (one hk) l (one hl)

end MathPapers.Combinatorics.BKWMixedHoldArm
