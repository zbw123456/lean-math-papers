import MathPapers.Combinatorics.BKWCrownBundleCounts

/-! Local lists at the uncoloured cluster and its distinguished external edge. -/
namespace MathPapers.Combinatorics.BKWCrownBundleRoom
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon
variable {n m k : ℕ}

theorem count_free (G : Multi n m) (L : Item n m → List ℕ) (D C : Active n m) (i)
    (sub : C ⊆ D) (hits : ∀ a ∈ C, conflict G i a) (w : Table n m ℕ) :
    (L i).toFinset.card + C.card ≤ (free G L Dᶜ w i).toFinset.card + (neighbors G univ i).card := by
  have ss : neighbors G Dᶜ i ∪ C ⊆ neighbors G univ i := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_union.mp ha).elim (fun h => (mem_filter.mp h).2) (hits a)
  have dis : Disjoint (neighbors G Dᶜ i) C :=
    disjoint_left.mpr fun _ h h' => (mem_compl.mp (mem_filter.mp h).1) (sub h')
  have le := card_le_card ss
  rw [card_union_of_disjoint dis] at le
  have := free_card G L Dᶜ w i
  omega

theorem finish (G : Multi n m) {x y e} (link : linked G x y) (hit : incident G x e)
    (far : ¬ incident G y e) (dx : d G x ≤ mult G x y + 1) (dy : d G y ≤ mult G x y + 1)
    (localSize : mult G x y + 3 ≤ k) (globalSize : maxDegree G + 2 ≤ k)
    (L : Item n m → List ℕ) (supply : ∀ i, k ≤ (L i).toFinset.card)
    (w : Table n m ℕ) (ok : valid G L (insert (Sum.inr e) (cluster G x y))ᶜ w) :
    ∃ v, valid G L univ v := by
  let B := cluster G x y
  let t : Item n m := .inr e
  let D := insert t B
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have hy : Sum.inl y ∈ B := by simp [B,cluster]
  have ht : t ∉ B := by simp [B,t,cluster,mem_bundle,far]
  have size : B.card = mult G x y + 2 := cluster_card G ne
  have skip : ¬ conflict G (.inl y) t := far
  refine BKWCrownBundlePaste.block G L B hx hy (by simpa) ht skip w ok ?_ ?_ ?_
  · intro i hi away
    have meet := outside_touch G hit far hi away
    have le := count_free G L D (insert t (B.erase i)) i
      (insert_subset_insert t (erase_subset ..)) (by
        intro j hj
        rcases mem_insert.mp hj with rfl|a
        · exact meet
        exact BKWCrownBundleCounts.clique G link hi (mem_of_mem_erase a) (mem_erase.mp a).1.symm) w
    rw [card_insert_of_not_mem (show t ∉ B.erase i from fun h => ht (mem_of_mem_erase h)),
      card_erase_add_one hi] at le
    have := total_bound G ne dx dy hi
    have := supply i
    change B.card ≤ (free G L Dᶜ w i).toFinset.card
    omega
  · have le := count_free G L D (B.erase (.inl y)) (.inl y)
      ((erase_subset ..).trans (subset_insert ..)) (fun _ a =>
        BKWCrownBundleCounts.clique G link hy (mem_of_mem_erase a) (mem_erase.mp a).1.symm) w
    have := card_erase_add_one hy
    have := total_bound G ne dx dy hy
    have := supply (.inl y)
    change B.card ≤ (free G L Dᶜ w (.inl y)).toFinset.card+1
    omega
  · have le := count_free G L D (B.erase (.inl y)) t
      ((erase_subset ..).trans (subset_insert ..)) (fun _ a =>
        flip_conflict G (outside_touch G hit far (mem_of_mem_erase a) (mem_erase.mp a).1)) w
    have := card_erase_add_one hy
    have bound : (neighbors G univ t).card ≤ d G x + maxDegree G := outside_bound G hit
    have := supply t
    change 2 ≤ (free G L Dᶜ w t).toFinset.card
    omega

end MathPapers.Combinatorics.BKWCrownBundleRoom
