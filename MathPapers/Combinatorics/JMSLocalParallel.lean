import MathPapers.Combinatorics.JMSLocalPaint

/-! Extract the local feasibility certificate from the earlier parallel-bundle argument.
The algorithm only enumerates assignments on five items. -/
namespace MathPapers.Combinatorics.JMSLocalParallel
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWCrownBundleHall
  BKWCrownBundleRoom JMSLocalPaint
variable {n m k : ℕ}

theorem block (G : Multi n m) (L : Item n m → List ℕ) (B : Active n m) {x y t : Item n m}
    (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (ht : t ∉ B) (skip : ¬ conflict G y t)
    (w : Table n m ℕ)
    (room : ∀ i ∈ B, i ≠ y → B.card ≤ (free G L (insert t B)ᶜ w i).toFinset.card)
    (exception : B.card ≤ (free G L (insert t B)ᶜ w y).toFinset.card+1)
    (two : 2 ≤ (free G L (insert t B)ᶜ w t).toFinset.card) :
    ∃ f, Fits G L (insert t B) w f := by
  obtain ⟨f,supply,inj,sep⟩ := reserve B (fun i => (free G L (insert t B)ᶜ w i).toFinset)
    hx hy ne ht room exception two
  refine ⟨f,supply,?_⟩
  intro i hi j hj link
  rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
  · exact (BKWSevenPaint.no_self G _ link).elim
  · exact (sep j b (by rintro rfl; exact skip (flip_conflict G link))).symm
  · exact sep i a (by rintro rfl; exact skip link)
  · exact fun eq => BKWSevenPaint.no_self G j ((inj a b eq) ▸ link)

theorem feasible (G : Multi n m) {x y e} (link : linked G x y) (hit : incident G x e)
    (far : ¬ incident G y e) (dx : d G x ≤ mult G x y + 1) (dy : d G y ≤ mult G x y + 1)
    (localSize : mult G x y + 3 ≤ k) (globalSize : maxDegree G + 2 ≤ k)
    (L : Item n m → List ℕ) (supply : ∀ i, k ≤ (L i).toFinset.card)
    (w : Table n m ℕ) :
    ∃ f, Fits G L (insert (Sum.inr e) (cluster G x y)) w f := by
  let B := cluster G x y
  let t : Item n m := .inr e
  let D := insert t B
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have hy : Sum.inl y ∈ B := by simp [B,cluster]
  have ht : t ∉ B := by simp [B,t,cluster,mem_bundle,far]
  have size : B.card = mult G x y + 2 := cluster_card G ne
  have skip : ¬ conflict G (.inl y) t := far
  refine block G L B hx hy (by simpa) ht skip w ?_ ?_ ?_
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

def deleted (G : Multi n m) (x y : Fin n) (e : Fin m) :=
  insert (Sum.inr e) (cluster G x y)

theorem size (G : Multi n m) {x y e} (link : linked G x y) (far : ¬ incident G y e)
    (double : mult G x y = 2) : (deleted G x y e).card = 5 := by
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have absent : Sum.inr e ∉ cluster G x y := by simp [cluster,mem_bundle,far]
  rw [deleted,card_insert_of_not_mem absent,cluster_card G ne,double]

theorem success (G : Multi n m) {x y e} (link : linked G x y) (hit : incident G x e)
    (far : ¬ incident G y e) (double : mult G x y = 2) (cap : maxDegree G ≤ 3)
    (L : Item n m → List ℕ) (supply : ∀ i, 5 ≤ (L i).toFinset.card)
    (w : Table n m ℕ) : ∃ f, pick G L (deleted G x y e) w = some f := by
  have dx : d G x ≤ 3 := (star_le G x).trans cap
  have dy : d G y ≤ 3 := (star_le G y).trans cap
  exact JMSLocalPaint.success G L _ w
    (feasible G (k := 5) link hit far (by omega) (by omega) (by omega) (by omega) L supply w)

end MathPapers.Combinatorics.JMSLocalParallel
