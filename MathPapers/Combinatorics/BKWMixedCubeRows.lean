import MathPapers.Combinatorics.BKWMixedCubeReserve

namespace MathPapers.Combinatorics.BKWMixedCubeRows
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeArm BKWMixedCubeReserve BKWSevenBatch

noncomputable def middle (h : Setting G b) (i : Idx G b) :=
  (edges (base h)).filter fun k => ¬ incident G (z h i) k ∧ ¬ incident G (w h i) k

theorem left_active (g : Cubic h i) {k} (p : k ∈ leftArm h i) : Sum.inr k ∈ base h := by
  obtain ⟨a,c⟩ := fresh g (first h i) p
  have out : Sum.inr k ∉ region h := by
    intro q
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp q
    rw [unique g j] at hj
    have mem := inr_mem_disjSum.mp hj
    simp only [band,mem_insert,mem_bundle] at mem
    rcases mem with rfl|rfl|u
    · exact a (first h i).2.2.2.2.1
    · exact c (second h i).2.2.2.2.1
    exact a u.1
  simp [BKWMixedTightRoom.base,edges,out]

theorem right_active (g : Cubic h i) {k} (p : k ∈ rightArm h i) : Sum.inr k ∈ base h := by
  obtain ⟨a,c⟩ := fresh g (second h i) p
  have out : Sum.inr k ∉ region h := by
    intro q
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp q
    rw [unique g j] at hj
    have mem := inr_mem_disjSum.mp hj
    simp only [band,mem_insert,mem_bundle] at mem
    rcases mem with rfl|rfl|u
    · exact c (first h i).2.2.2.2.1
    · exact a (second h i).2.2.2.2.1
    exact c u.1
  simp [BKWMixedTightRoom.base,edges,out]

theorem active (h : Setting G b) (i : Idx G b) {k} (p : Sum.inr k ∈ base h) :
    ¬ incident G (x i) k ∧ ¬ incident G (y i) k := by
  obtain ⟨j,eq,out⟩ := old h p
  obtain rfl := Sum.inr.inj eq
  exact out i

theorem separate (g : Cubic h i) {k} :
    Sum.inr k ∈ base h \ tags (middle h i) ↔ k ∈ leftArm h i ∨ k ∈ rightArm h i := by
  rw [mem_sdiff,mem_tags]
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
    · exact ⟨left_active g p,fun k => (mem_filter.mp k).2.1 (mem_filter.mp (mem_of_mem_erase p)).2⟩
    exact ⟨right_active g p,fun k => (mem_filter.mp k).2.2 (mem_filter.mp (mem_of_mem_erase p)).2⟩

theorem in_rest (g : Cubic h i) {k a} (p : k ∈ middle h i) (hit : incident G a k) : a ∈ rest h := by
  obtain ⟨m,az,aw⟩ := mem_filter.mp p
  obtain ⟨ax,ay⟩ := active h i (mem_filter.mp m).2
  apply (local_rest g).mpr
  simp only [points,mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl) <;> contradiction

theorem middle_degree (g : Cubic h i) {a} (p : a ∈ rest h) : degree G (middle h i) a ≤ 2 := by
  have k : ∃ t, incident G a t ∧ t ∉ middle h i := by
    cases s : b a
    · obtain ⟨t,q⟩ := to_z g p s
      rcases q with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨t,.inl l.symm,fun u => (mem_filter.mp u).2.1 (.inr r.symm)⟩
      · exact ⟨t,.inr r.symm,fun u => (mem_filter.mp u).2.1 (.inl l.symm)⟩
    · obtain ⟨t,q⟩ := to_w g p s
      rcases q with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨t,.inl l.symm,fun u => (mem_filter.mp u).2.2 (.inr r.symm)⟩
      · exact ⟨t,.inr r.symm,fun u => (mem_filter.mp u).2.2 (.inl l.symm)⟩
  obtain ⟨t,q,no⟩ := k
  have sub : incidentRows G (middle h i) a ⊆ arm G a t := fun _ j =>
    mem_erase.mpr ⟨by rintro rfl; exact no (mem_filter.mp j).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp j).2⟩⟩
  exact (card_le_card sub).trans (size g q).le

end MathPapers.Combinatorics.BKWMixedCubeRows
