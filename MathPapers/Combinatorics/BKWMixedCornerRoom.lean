import MathPapers.Combinatorics.BKWMixedCornerBlock

namespace MathPapers.Combinatorics.BKWMixedCornerRoom
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainRoom

def zone (G : Multi n m) (x y : Fin n) (e : Fin m) : Active n m :=
  insert (.inr e) (cluster G y x)

theorem room (G : Multi n m) (cap : maxDegree G ≤ 3) {x y z e} (c : Corner G x y z e)
    (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    BKWMixedCornerHall.Room (cluster G y x) (fun i => (free G L (zone G x y e)ᶜ w i).toFinset)
      (.inl x) (.inl y) := by
  let B := cluster G y x
  let D := zone G x y e
  let t : Item n m := .inr e
  have ne := corner_ne G c
  have size : B.card = 4 := by simp [B,cluster_card G ne,c.2.1]
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have hy : Sum.inl y ∈ B := by simp [B,cluster]
  have ht : t ∉ B := row_out G c
  have sub : B ⊆ D := subset_insert ..
  have bd {i} (h : i ∈ B) : (neighbors G univ i).card ≤ 5 := by
    have d3 (z) : d G z ≤ mult G y x + 1 := by rw [c.2.1]; exact (star_le G z).trans cap
    exact (total_bound G ne (d3 y) (d3 x) h).trans (by simp [c.2.1])
  have cl {i} (h : i ∈ B) : ∀ a ∈ B.erase i, conflict G i a := fun _ q =>
    BKWCrownBundleCounts.clique G c.1 h (mem_of_mem_erase q) (mem_erase.mp q).1.symm
  have sb {i} : insert t (B.erase i) ⊆ D :=
    insert_subset (mem_insert_self ..) ((erase_subset ..).trans sub)
  have ct {i} (h : i ∈ B) : (insert t (B.erase i)).card = 4 := by
    rw [card_insert_of_not_mem (fun a => ht (mem_of_mem_erase a)),card_erase_add_one h,size]
  have hit {i} (h : i ∈ B) (a : i ≠ .inl x) : ∀ j ∈ insert t (B.erase i), conflict G i j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|b
    · exact flip_conflict G (row_hits G c (mem_erase.mpr ⟨a,h⟩))
    exact cl h j b
  refine ⟨size,hx,hy,by simpa using ne.symm,?_,?_⟩
  · intro i hi
    have b := bd hi
    change 3 ≤ (free G L Dᶜ w i).toFinset.card
    by_cases h : i = .inl x
    · subst i
      have := count_free G L D _ _ ((erase_subset ..).trans sub) (cl hx) w
      have := card_erase_add_one hx
      have := s.1 x
      omega
    have r := count_free G L D _ i sb (hit hi h) w
    rw [ct hi] at r
    have low : 4 ≤ (L i).toFinset.card := by
      cases i with
      | inl z => exact le_trans (by decide : 4 ≤ 5) (s.1 z)
      | inr z => exact s.2 z
    omega
  · have r := count_free G L D _ _ sb (hit hy (by simpa using ne)) w
    rw [ct hy] at r
    have := bd hy
    have := s.1 y
    change 4 ≤ (free G L Dᶜ w (.inl y)).toFinset.card
    omega

theorem choice_count (G : Multi n m) (cap : maxDegree G ≤ 3) {x y z e}
    (c : Corner G x y z e) (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    4 ≤ (free G L (zone G x y e)ᶜ w (.inr e)).toFinset.card + d G z := by
  let B := cluster G y x
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have size : B.card = 4 := by simp [B,cluster_card G (corner_ne G c),c.2.1]
  have r := count_free G L (zone G x y e) (B.erase (.inl x)) (.inr e)
    ((erase_subset ..).trans (subset_insert ..)) (fun _ => row_hits G c) w
  have := card_erase_add_one hx
  have := outside_bound G c.2.2.2.2.2
  have := s.2 e
  omega

end MathPapers.Combinatorics.BKWMixedCornerRoom
