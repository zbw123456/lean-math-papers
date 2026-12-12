import MathPapers.Combinatorics.HMTPartitionLayers

/-! Merging two colours that never occur together preserves the size of every
list and cannot make an uncolourable instance colourable. This is the pair
coverage part of Hanson–MacGillivray–Toft Lemma 1. -/
namespace MathPapers.Combinatorics.HMTMinimalPalette

open Finset HMTPartitionLayers
variable {a b k : ℕ}

def listsOfSize (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (k : ℕ) :=
  (∀ i, (L i).card = k) ∧ ∀ j, (R j).card = k

def mapRows (f : ℕ → ℕ) (L : Fin a → Finset ℕ) := fun i => (L i).image f

theorem pool_image (f : ℕ → ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) :
    pool (mapRows f L) (mapRows f R) = (pool L R).image f := by
  simp only [pool,image_union,biUnion_image]
  rfl

theorem pullback (f : ℕ → ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) :
    hits (mapRows f L) (mapRows f R) → hits L R := by
  rintro ⟨A,left,right⟩
  refine ⟨(pool L R).filter (fun z => f z ∈ A),fun i => ?_,fun j => ?_⟩
  · obtain ⟨_,mem,inside⟩ := left i
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    exact ⟨z,hz,mem_filter.mpr ⟨left_sub _ _ _ hz,inside⟩⟩
  · obtain ⟨_,mem,out⟩ := right j
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    exact ⟨z,hz,fun h => out (mem_filter.mp h).2⟩

def merge (x y z : ℕ) := if z = y then x else z

theorem merge_row (x y : ℕ) (S : Finset ℕ) (apart : ¬(x ∈ S ∧ y ∈ S)) :
    (S.image (merge x y)).card = S.card := by
  apply card_image_of_injOn
  intro u hu v hv eq
  by_cases a : u=y <;> by_cases b : v=y <;> simp_all [merge]

theorem merge_less {x y : ℕ} {U : Finset ℕ} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    (U.image (merge x y)).card < U.card := by
  apply lt_of_le_of_ne card_image_le
  intro eq
  exact ne ((injOn_of_card_image_eq eq) hx hy (by simp [merge,ne]))

def pairsCovered (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) :=
  ∀ x ∈ pool L R, ∀ y ∈ pool L R, x ≠ y → (∃ i, x ∈ L i ∧ y ∈ L i) ∨ ∃ j, x ∈ R j ∧ y ∈ R j

theorem minimal (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (sizes : listsOfSize L R k) (bad : ¬hits L R) :
    ∃ (L' : Fin a → Finset ℕ) (R' : Fin b → Finset ℕ),
      listsOfSize L' R' k ∧ ¬hits L' R' ∧ pairsCovered L' R' := by
  classical
  let inst := fun N => ∃ (A : Fin a → Finset ℕ) (B : Fin b → Finset ℕ),
    listsOfSize A B k ∧ ¬hits A B ∧ (pool A B).card = N
  have found : ∃ N, inst N := ⟨_,L,R,sizes,bad,rfl⟩
  obtain ⟨A,B,hsize,no,card⟩ := Nat.find_spec found
  refine ⟨A,B,hsize,no,?_⟩
  intro x hx y hy ne
  by_contra absent
  have sa (i) : ¬(x ∈ A i ∧ y ∈ A i) := fun h => absent (Or.inl ⟨i,h⟩)
  have sb (j) : ¬(x ∈ B j ∧ y ∈ B j) := fun h => absent (Or.inr ⟨j,h⟩)
  let f := merge x y
  have next : inst ((pool (mapRows f A) (mapRows f B)).card) :=
    ⟨_,_,⟨fun i => (merge_row x y _ (sa i)).trans (hsize.1 i),
           fun j => (merge_row x y _ (sb j)).trans (hsize.2 j)⟩,
      (fun h => no (pullback f A B h)),rfl⟩
  have lower := Nat.find_min' found next
  rw [←card,pool_image] at lower
  exact (not_lt_of_ge lower) (merge_less hx hy ne)

theorem pair_count (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (sizes : listsOfSize L R k)
    (full : pairsCovered L R) : (pool L R).card.choose 2 ≤ (a+b)*k.choose 2 := by
  have sub : (pool L R).powersetCard 2 ⊆
      (univ.biUnion fun i => (L i).powersetCard 2) ∪ (univ.biUnion fun j => (R j).powersetCard 2) := by
    intro S h
    obtain ⟨s,size⟩ := mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size
    obtain ⟨i,hx,hy⟩ | ⟨j,hx,hy⟩ := full x (s (by simp)) y (s (by simp)) ne
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),size⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),size⟩⟩)
  have lcount := card_biUnion_le_card_mul univ (fun i => (L i).powersetCard 2) (k.choose 2)
    (fun i _ => by rw [card_powersetCard,sizes.1 i])
  have rcount := card_biUnion_le_card_mul univ (fun j => (R j).powersetCard 2) (k.choose 2)
    (fun j _ => by rw [card_powersetCard,sizes.2 j])
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add lcount rcount))
  simpa only [card_powersetCard,card_univ,Fintype.card_fin,Nat.add_mul] using bound

end MathPapers.Combinatorics.HMTMinimalPalette
