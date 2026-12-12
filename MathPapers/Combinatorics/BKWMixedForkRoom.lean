import MathPapers.Combinatorics.BKWMixedForkShape

namespace MathPapers.Combinatorics.BKWMixedForkRoom
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainRoom BKWMixedCornerRoom BKWMixedForkShape

theorem room (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v z e f} (c : Fork G x y u v z e f)
    (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    Room (cluster G y x) (fun i => (free G L (block G x y u v z e f)ᶜ w i).toFinset)
      (.inl x) (.inl y) false := by
  let B := cluster G y x
  let D := block G x y u v z e f
  let t : Item n m := .inr e
  have ne := corner_ne G c.1
  have size : B.card = 4 := by simp [B,cluster_card G ne,c.1.2.1]
  have hx : Sum.inl x ∈ B := by simp [B,cluster]
  have hy : Sum.inl y ∈ B := by simp [B,cluster]
  have ht : t ∉ B := row_out G c.1
  have sub : B ⊆ D := (subset_insert ..).trans (subset_union_left.trans (subset_insert ..))
  have bd {i} (h : i ∈ B) : (neighbors G univ i).card ≤ 5 := by
    have d3 (z) : d G z ≤ mult G y x + 1 := by rw [c.1.2.1]; exact (star_le G z).trans cap
    exact (total_bound G ne (d3 y) (d3 x) h).trans (by simp [c.1.2.1])
  have cl {i} (h : i ∈ B) : ∀ a ∈ B.erase i, conflict G i a := fun _ q =>
    BKWCrownBundleCounts.clique G c.1.1 h (mem_of_mem_erase q) (mem_erase.mp q).1.symm
  have sb {i} : insert t (B.erase i) ⊆ D :=
    insert_subset (by simp [D,t,BKWMixedForkShape.block,zone]) ((erase_subset ..).trans sub)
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
  · have hs : Sum.inl z ∈ D := by simp [D,BKWMixedForkShape.block]
    have r := count_free G L D (insert (.inl z) (insert t (B.erase (.inl y)))) (.inl y) (insert_subset hs sb) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|a
      · exact center_link G c.1
      exact hit hy (by simpa using ne) _ a) w
    rw [card_insert_of_not_mem (by simp [t,B,unused G c.1]),ct hy] at r
    have := bd hy
    have := s.1 y
    change 5 ≤ (free G L Dᶜ w (.inl y)).toFinset.card
    omega
  · simp

theorem hub (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v z e f}
    (c : Fork G x y u v z e f) (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    3 ≤ (free G L (block G x y u v z e f)ᶜ w (.inl z)).toFinset.card := by
  let D := block G x y u v z e f
  let Q : Active n m := {.inl y,.inl v,.inr e,.inr f}
  have size : Q.card = 4 := by simp [Q,c.2.2,sep_rows G c]
  have sub : Q ⊆ D := by
    intro i hi
    simp only [Q,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [D,BKWMixedForkShape.block,zone,cluster]
  have r := count_free G L D Q (.inl z) sub (by
    intro i hi
    simp only [Q,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact swap G (center_link G c.1)
    · exact swap G (center_link G c.2.1)
    · exact c.1.2.2.2.2.2
    · exact c.2.1.2.2.2.2.2) w
  rw [size,vertex_count] at r
  have one : 1 ≤ mult G y z :=
    card_pos.mpr ⟨e,(mem_bundle G).mpr ⟨c.1.2.2.2.2.1,c.1.2.2.2.2.2⟩⟩
  have sym : mult G z y = mult G y z := congrArg Finset.card (bundle_swap G z y)
  have := distinct_bound G c.1.2.2.2.1.symm
  have bound : d G z ≤ 3 := (star_le G z).trans cap
  have := s.1 z
  change 3 ≤ (free G L Dᶜ w (.inl z)).toFinset.card
  omega

theorem spoke (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v z e f}
    (c : Fork G x y u v z e f) (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    3 ≤ (free G L (block G x y u v z e f)ᶜ w (.inr e)).toFinset.card := by
  let D := block G x y u v z e f
  let B := cluster G y x
  let A := B.erase (.inl x)
  let Q : Active n m := insert (.inl z) (insert (.inr f) A)
  have sub : B ⊆ D :=
    (subset_insert ..).trans (subset_union_left.trans (subset_insert ..))
  have miss : Sum.inr f ∉ B := BKWMixedForkShape.outside G c.1 c.2.1.2.2.2.2.2
  have size : Q.card = 5 := by
    have hx : Sum.inl x ∈ B := by simp [B,cluster]
    have eq : B.card = 4 := by simp [B,cluster_card G (corner_ne G c.1),c.1.2.1]
    unfold Q A
    rw [card_insert_of_not_mem (by simp [B,unused G c.1]),
      card_insert_of_not_mem (fun a => miss (mem_of_mem_erase a)),card_erase_add_one hx,eq]
  have ss : Q ⊆ D := insert_subset (mem_insert_self ..)
    (insert_subset (by simp [D,BKWMixedForkShape.block,zone]) ((erase_subset ..).trans sub))
  have r := count_free G L D Q (.inr e) ss (by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · exact c.1.2.2.2.2.2
    rcases mem_insert.mp a with rfl|b
    · exact BKWCrownBrooksCut.same_star G (x := z) c.1.2.2.2.2.2 c.2.1.2.2.2.2.2
        (by simpa using sep_rows G c)
    exact row_hits G c.1 b) w
  rw [size] at r
  have := outside_bound G c.1.2.2.2.2.2
  have bound : d G z ≤ 3 := (star_le G z).trans cap
  have := s.2 e
  change 3 ≤ (free G L Dᶜ w (.inr e)).toFinset.card
  omega

end MathPapers.Combinatorics.BKWMixedForkRoom
