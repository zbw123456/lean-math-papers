import MathPapers.Combinatorics.BKWMixedPackPort

namespace MathPapers.Combinatorics.BKWMixedPackCount
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort

noncomputable def west (h : Setting G b) : Nodes n :=
  univ.image (x (G := G) (b := b)) ∪ univ.image (w h)

noncomputable def east (h : Setting G b) : Nodes n :=
  univ.image (y (G := G) (b := b)) ∪ univ.image (z h)

noncomputable def cover (h : Setting G b) : Nodes n := west h ∪ east h

theorem west_size (h : Setting G b) : (west h).card = 2 * (pairs G b).card := by
  have dis : Disjoint (univ.image (x (G := G) (b := b))) (univ.image (w h)) := by
    refine disjoint_left.mpr ?_
    intro a i j
    obtain ⟨s,_,rfl⟩ := mem_image.mp i
    obtain ⟨t,_,eq⟩ := mem_image.mp j
    exact disjoint_xw h s t eq.symm
  unfold west
  rw [card_union_of_disjoint dis,card_image_of_injective _ (inject_x h),
    card_image_of_injective _ (inject_w h),two_mul]
  simp [Idx]

theorem east_size (h : Setting G b) : (east h).card = 2 * (pairs G b).card := by
  have dis : Disjoint (univ.image (y (G := G) (b := b))) (univ.image (z h)) := by
    refine disjoint_left.mpr ?_
    intro a i j
    obtain ⟨s,_,rfl⟩ := mem_image.mp i
    obtain ⟨t,_,eq⟩ := mem_image.mp j
    exact disjoint_yz h s t eq.symm
  unfold east
  rw [card_union_of_disjoint dis,card_image_of_injective _ (inject_y h),
    card_image_of_injective _ (inject_z h),two_mul]
  simp [Idx]

theorem west_color (h : Setting G b) {a} (p : a ∈ west h) : b a = false := by
  rcases mem_union.mp p with q|q
  · obtain ⟨i,_,rfl⟩ := mem_image.mp q; exact (mem i).1
  · obtain ⟨i,_,rfl⟩ := mem_image.mp q; exact (colors h i).2.2.2

theorem east_color (h : Setting G b) {a} (p : a ∈ east h) : b a = true := by
  rcases mem_union.mp p with q|q
  · obtain ⟨i,_,rfl⟩ := mem_image.mp q; exact (mem i).2.1
  · obtain ⟨i,_,rfl⟩ := mem_image.mp q; exact (colors h i).2.2.1

theorem cover_size (h : Setting G b) : (cover h).card = 4 * (pairs G b).card := by
  have dis : Disjoint (west h) (east h) := by
    intro S a c v hv
    have := (west_color h (a hv)).symm.trans (east_color h (c hv))
    contradiction
  unfold cover
  rw [card_union_of_disjoint dis,west_size,east_size]
  omega

theorem degree_three (h : Setting G b) {a} (p : a ∈ cover h) : d G a = 3 := by
  rcases mem_union.mp p with q|q <;> rcases mem_union.mp q with t|t <;>
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
  · exact (degrees h i).1
  · exact (degrees h i).2.2.2
  · exact (degrees h i).2.1
  · exact (degrees h i).2.2.1

theorem order (h : Setting G b) : 4 * (pairs G b).card ≤ n := by
  simpa only [cover_size,Fintype.card_fin] using card_le_univ (cover h)

theorem rows (h : Setting G b) : 6 * (pairs G b).card ≤ m := by
  have total : ∑ a : Fin n, d G a = 2*m := by
    have eq := BKWSevenDensity.handshake G univ
    rw [sum_subset (subset_univ _) (fun x _ hx => ?_)] at eq
    · simpa using eq
    · simp [BKWSevenState.support] at hx
      omega
  have le : ∑ a ∈ cover h, d G a ≤ ∑ a : Fin n, d G a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  rw [sum_congr rfl (fun a ha => degree_three h ha),sum_const,smul_eq_mul,cover_size,total] at le
  omega

theorem equality (h : Setting G b) : 4 * (pairs G b).card = n ↔ cover h = univ := by
  rw [←cover_size h]
  simpa using (card_eq_iff_eq_univ (s := cover h))

end MathPapers.Combinatorics.BKWMixedPackCount
