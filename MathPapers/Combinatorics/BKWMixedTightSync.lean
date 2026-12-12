import MathPapers.Combinatorics.BKWMixedTightRoom

namespace MathPapers.Combinatorics.BKWMixedTightSync
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock

theorem choose_w (h : Setting G b) (i : Idx G b) (R : Finset ℕ) (size : 3 ≤ R.card)
    (r : Idx G b → ℕ) : ∃ c ∈ R, ∀ j, linked G (w h i) (z h j) → c ≠ r j := by
  let A := univ.filter (fun j => linked G (w h i) (z h j))
  have sub : A.image (z h) ⊆ (nbr G univ (w h i)).erase (y i) := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨(disjoint_yz h i j).symm,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩⟩
  have count := card_le_card sub
  have hit : y i ∈ nbr G univ (w h i) :=
    mem_filter.mpr ⟨mem_univ _,swap G (center_link G (second h i))⟩
  rw [card_image_of_injective _ (inject_z h),card_erase_of_mem hit] at count
  have small : (nbr G univ (w h i)).card ≤ 3 :=
    (BKWThresholdAlternating.few G (w h i)).trans (degrees h i).2.2.2.le
  obtain ⟨c,hc,miss⟩ := exists_mem_not_mem_of_card_lt_card
    (show (A.image r).card < R.card from lt_of_le_of_lt card_image_le (by omega))
  exact ⟨c,hc,fun j l q => miss (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,l⟩,q.symm⟩)⟩

def Good (h : Setting G b) (P : Item n m → Finset ℕ) (i : Idx G b)
    (r s p q : ℕ) (a : Item n m → ℕ) :=
  r ∈ P (.inl (z h i)) ∧ s ∈ P (.inl (w h i)) ∧ p ∈ P (.inr (e h i)) ∧ q ∈ P (.inr (f h i)) ∧
  p ≠ r ∧ q ≠ s ∧ Set.InjOn a (cluster G (x i) (y i)) ∧
  (∀ t ∈ cluster G (x i) (y i), a t ∈ P t) ∧ a (.inl (x i)) ≠ r ∧ a (.inl (y i)) ≠ s ∧
  (∀ t ∈ cluster G (x i) (y i), t ≠ .inl (y i) → a t ≠ p) ∧
  (∀ t ∈ cluster G (x i) (y i), t ≠ .inl (x i) → a t ≠ q)

theorem sync (h : Setting G b) (P : Item n m → Finset ℕ) (room : BKWMixedTightRoom.Room h P) :
    ∃ r s p q : Idx G b → ℕ, ∃ a : Idx G b → Item n m → ℕ,
      (∀ i, Good h P i (r i) (s i) (p i) (q i) (a i)) ∧
      ∀ i j, linked G (w h i) (z h j) → s i ≠ r j := by
  have localPair (i : Idx G b) := BKWMixedTightChoice.pair (P (.inl (x i))) (P (.inl (y i)))
    (P (.inl (z h i))) (P (.inr (e h i))) (P (.inr (f h i)))
    (room i).1 (room i).2.1 (room i).2.2.1 (room i).2.2.2.2.1 (room i).2.2.2.2.2.1
  choose r hr p hp pr ok using localPair
  choose s hs adj using fun i => choose_w h i _ (room i).2.2.2.1 r
  choose q hq qs wide using fun i => ok i (s i)
  have pick (i : Idx G b) := BKWMixedTightChoice.clique (cluster G (x i) (y i)) P
    (x := .inl (x i)) (y := .inl (y i))
    (by rw [cluster_card G (ne i),(mem i).2.2]) (by simp [cluster]) (by simp [cluster])
    (by simpa using ne i) (room i).2.2.2.2.2.2 (room i).1 (room i).2.1
    (r i) (s i) (p i) (q i) (wide i)
  choose a ha using pick
  exact ⟨r,s,p,q,a,fun i => ⟨hr i,hs i,hp i,hq i,pr i,qs i,ha i⟩,adj⟩

end MathPapers.Combinatorics.BKWMixedTightSync
