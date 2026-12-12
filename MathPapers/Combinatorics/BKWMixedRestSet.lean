import MathPapers.Combinatorics.BKWMixedTightResult

namespace MathPapers.Combinatorics.BKWMixedRestSet
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

noncomputable def rest (h : Setting G b) : Nodes n :=
  univ.filter fun a => d G a = 3 ∧ a ∉ cover h

theorem member (h : Setting G b) {a} : a ∈ rest h ↔ d G a = 3 ∧ a ∉ cover h := by simp [rest]

theorem in_cover (h : Setting G b) (i : Idx G b) {a} (p : a ∈ points h i) : a ∈ cover h := by
  simp only [points,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem count (h : Setting G b) : (rest h).card + 4*(pairs G b).card + 2*n = 2*m := by
  have dis : Disjoint (rest h) (cover h) :=
    disjoint_left.mpr fun _ p q => ((member h).mp p).2 q
  have eq : rest h ∪ cover h = (lows G)ᶜ := by
    ext a
    have := BKWMixedPackShore.minimum h a
    have cap : d G a ≤ 3 := (star_le G a).trans h.cap
    simp only [mem_union,member,mem_compl,lows,mem_filter,mem_univ,true_and]
    by_cases v : a ∈ cover h
    · simp [v,degree_three h v]
    simp [v]
    omega
  have k := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,cover_size] at k
  have t := card_add_card_compl (lows G)
  rw [Fintype.card_fin] at t
  have := num_low h
  omega

noncomputable def nearZ (h : Setting G b) (a : Fin n) :=
  univ.filter (fun i => linked G a (z h i))

noncomputable def nearHigh (h : Setting G b) (a : Fin n) :=
  (rest h).filter (linked G a)

def Light (h : Setting G b) :=
  ∀ a ∈ rest h, (b a = false → (nearZ h a).card ≤ 1) ∧ (b a = true → (nearHigh h a).card ≤ 1)

theorem few (h : Setting G b) (bundles : (pairs G b).card ≤ 1) (small : (rest h).card ≤ 2) :
    Light h := by
  intro a ha
  constructor
  · intro _
    have c := card_le_univ (nearZ h a)
    exact c.trans (show Fintype.card (Idx G b) ≤ 1 by simpa [Idx] using bundles)
  · intro _
    have sub : nearHigh h a ⊆ (rest h).erase a := by
      intro c hc
      obtain ⟨q,r⟩ := mem_filter.mp hc
      exact mem_erase.mpr ⟨by rintro rfl; exact BKWVertexGraph.no_self G _ r,q⟩
    have t := card_le_card sub
    rw [card_erase_of_mem ha] at t
    omega

theorem one_bank (h : Setting G b) (alone : ∀ a ∈ rest h, b a = true) : Light h := by
  intro a ha
  have ba := alone a ha
  constructor
  · intro t; rw [ba] at t; contradiction
  · intro _
    apply card_le_one.mpr
    intro c hc _ _
    obtain ⟨p,q⟩ := mem_filter.mp hc
    exact (h.side _ (mem_univ _) _ (mem_univ _) q (ba.trans (alone c p).symm)).elim

end MathPapers.Combinatorics.BKWMixedRestSet
