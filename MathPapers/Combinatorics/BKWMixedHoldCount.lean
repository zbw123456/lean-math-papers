import MathPapers.Combinatorics.BKWMixedHoldReserve

namespace MathPapers.Combinatorics.BKWMixedHoldCount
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

open BKWMixedHoldArm BKWSevenBatch BKWMixedChainRoom

theorem single (h : Setting G b) (i : Idx G b) {a} (az : a ≠ z h i) (aw : a ≠ w h i) :
    (neighbors G (arms h i) (.inl a)).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨ta,tk⟩ := mem_filter.mp ht
  obtain ⟨ua,uk⟩ := mem_filter.mp hu
  obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ta).1
  obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp ua).1
  apply congrArg Sum.inr
  rcases (fixed_rows h i).mp ta with q|q <;> rcases (fixed_rows h i).mp ua with r|r
  · have one := (h.sep _ _ _ _ (first h i)).2 _ az.symm
    exact card_le_one.mp one k ((mem_bundle G).mpr ⟨(mem_filter.mp (mem_of_mem_erase q)).2,tk⟩)
      l ((mem_bundle G).mpr ⟨(mem_filter.mp (mem_of_mem_erase r)).2,uk⟩)
  · exact ((crossing h i q r tk uk).elim az aw).elim
  · exact ((crossing h i r q uk tk).elim az aw).elim
  · have one := (h.sep _ _ _ _ (second h i)).2 _ aw.symm
    exact card_le_one.mp one k ((mem_bundle G).mpr ⟨(mem_filter.mp (mem_of_mem_erase q)).2,tk⟩)
      l ((mem_bundle G).mpr ⟨(mem_filter.mp (mem_of_mem_erase r)).2,uk⟩)

theorem split_count (h : Setting G b) (i : Idx G b) (a : Fin n) :
    degree G (middle h i) a + (neighbors G (arms h i) (.inl a)).card ≤ 3 := by
  let A := incidentRows G (middle h i) a
  let Q : Active n m := (∅ : Nodes n).disjSum A
  let T := neighbors G (arms h i) (.inl a)
  have ss : Q ∪ T ⊆ (∅ : Nodes n).disjSum (BKWCut.star G a) := by
    intro t ht
    rcases mem_union.mp ht with p|p
    · rcases t with v|k
      · simp [Q] at p
      exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (inr_mem_disjSum.mp p)).2⟩)
    obtain ⟨q,r⟩ := mem_filter.mp p
    obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp q).1
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,r⟩)
  have dis : Disjoint Q T := by
    apply disjoint_left.mpr
    rintro (v|k) p q
    · simp [Q] at p
    exact (mem_sdiff.mp (mem_filter.mp q).1).2
      ((mem_tags ..).mpr (mem_filter.mp (inr_mem_disjSum.mp p)).1)
  have le := card_le_card ss
  rw [card_union_of_disjoint dis] at le
  simp only [Q,card_disjSum,card_empty,zero_add] at le
  exact le.trans ((star_le G a).trans h.cap)

theorem both (h : Setting G b) (i : Idx G b) {a k} (p : k ∈ middle h i) (t : incident G a k) :
    (neighbors G (arms h i) (.inl a)).card ≤ 1 := by
  apply single h i
  · rintro rfl; exact (mem_filter.mp p).2.1 t
  · rintro rfl; exact (mem_filter.mp p).2.2 t

theorem room (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (s : Supply L) :
    enough G L (base h) (middle h i) := by
  intro k hk
  let a := G.first.get k
  let c := G.second.get k
  have ha := BKWMixedHoldCount.both h i hk (show incident G a k from .inl rfl)
  have hc := BKWMixedHoldCount.both h i hk (show incident G c k from .inr rfl)
  have sub : neighbors G (arms h i) (.inr k) ⊆
      neighbors G (arms h i) (.inl a) ∪ neighbors G (arms h i) (.inl c) := by
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp p).1
    exact q.2.elim (fun x => mem_union_left _ (mem_filter.mpr ⟨p,x⟩))
      (fun x => mem_union_right _ (mem_filter.mpr ⟨p,x⟩))
  have t := (card_le_card sub).trans (card_union_le ..)
  have := split_count h i a
  have := split_count h i c
  apply le_trans _ (s.2 k)
  change max (degree G (middle h i) a) (degree G (middle h i) c) +
    (neighbors G (arms h i) (.inr k)).card ≤ 4
  omega

end MathPapers.Combinatorics.BKWMixedHoldCount
