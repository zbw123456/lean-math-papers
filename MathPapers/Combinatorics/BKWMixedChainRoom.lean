import MathPapers.Combinatorics.BKWMixedChainShape

namespace MathPapers.Combinatorics.BKWMixedChainRoom
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

def Supply (L : Item n m → List ℕ) :=
  (∀ x, 5 ≤ (L (.inl x)).toFinset.card) ∧ (∀ e, 4 ≤ (L (.inr e)).toFinset.card)

theorem room (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v e} (c : Bridge G x y u v e)
    (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    Room (cluster G y x) (fun i => (free G L (area G x y u v e)ᶜ w i).toFinset)
      (.inl x) (.inl y) (decide (linked G x u)) := by
  let B := cluster G y x
  let D := area G x y u v e
  let t : Item n m := .inr e
  have ne := corner_ne G c.1
  have size : B.card = 4 := by simp [B,cluster_card G ne,c.1.2.1]
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have hy : Sum.inl y ∈ B := by simp [B,cluster]
  have ht : t ∉ B := row_out G c.1
  have sub : B ⊆ D := subset_union_left.trans (subset_insert ..)
  have bd {i} (h : i ∈ B) : (neighbors G univ i).card ≤ 5 := by
    have d3 (z) : d G z ≤ mult G y x + 1 := by rw [c.1.2.1]; exact (star_le G z).trans cap
    exact (total_bound G ne (d3 y) (d3 x) h).trans (by simp [c.1.2.1])
  have cl {i} (h : i ∈ B) : ∀ a ∈ B.erase i, conflict G i a := fun _ q =>
    BKWCrownBundleCounts.clique G c.1.1 h (mem_of_mem_erase q) (mem_erase.mp q).1.symm
  have sb {i} : insert t (B.erase i) ⊆ D :=
    insert_subset (mem_insert_self ..) ((erase_subset ..).trans sub)
  have ct {i} (h : i ∈ B) : (insert t (B.erase i)).card = 4 := by
    rw [card_insert_of_not_mem (fun a => ht (mem_of_mem_erase a)),card_erase_add_one h,size]
  have hit {i} (h : i ∈ B) (a : i ≠ .inl x) : ∀ j ∈ insert t (B.erase i), conflict G i j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|b
    · exact flip_conflict G (row_hits G c.1 (mem_erase.mpr ⟨a,h⟩))
    exact cl h j b
  refine ⟨size,hx,hy,by simpa using ne.symm,?_,?_,?_⟩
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
  · have hs : Sum.inl v ∈ D := by simp [D,area,cluster]
    have r := count_free G L D (insert (.inl v) (insert t (B.erase (.inl y)))) (.inl y) (insert_subset hs sb) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|a
      · exact shared_link G c.1.2.2.2.1 c.1.2.2.2.2.1 c.1.2.2.2.2.2
      exact hit hy (by simpa using ne) _ a) w
    rw [card_insert_of_not_mem (by simp [t,B,unused G c.1]),ct hy] at r
    have := bd hy
    have := s.1 y
    change 5 ≤ (free G L Dᶜ w (.inl y)).toFinset.card
    omega
  · intro h
    have hs : Sum.inl u ∈ D := by simp [D,area,cluster]
    have r := count_free G L D (insert (.inl u) (B.erase (.inl x))) (.inl x)
      (insert_subset hs ((erase_subset ..).trans sub)) (by
        intro j hj
        rcases mem_insert.mp hj with rfl|a
        · exact of_decide_eq_true h
        exact cl hx _ a) w
    have miss : Sum.inl u ∉ B := by simp [B,cluster,c.2.1.2.2.1,c.2.2.symm]
    rw [card_insert_of_not_mem (fun h => miss (mem_of_mem_erase h)),card_erase_add_one hx,size] at r
    have := bd hx
    have := s.1 x
    change 4 ≤ (free G L Dᶜ w (.inl x)).toFinset.card
    omega

end MathPapers.Combinatorics.BKWMixedChainRoom
