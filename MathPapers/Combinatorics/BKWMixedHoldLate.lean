import MathPapers.Combinatorics.BKWMixedHoldPalette

namespace MathPapers.Combinatorics.BKWMixedHoldLate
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

open BKWMixedRestChoice

def Flexible (h : Setting G b) (i : Idx G b) :=
  ∀ (P : Item n m → Finset ℕ), (∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) →
    ∀ r : Idx G b → ℕ, ∃ C : Fin n → ℕ,
    (∀ a ∈ rest h, C a ∈ P (.inl a)) ∧
    (∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c) ∧
    ∀ a ∈ rest h, ∀ j, j ≠ i → linked G a (z h j) → C a ≠ r j

theorem reserve (h : Setting G b) (i : Idx G b) (R : Finset ℕ) (size : 3 ≤ R.card)
    (C : Fin n → ℕ) :
    ∃ t ∈ R,
      ∀ a ∈ rest h, linked G (z h i) a → t ≠ C a := by
  let A := (nbr G univ (z h i)).erase (x i)
  have hy : x i ∈ nbr G univ (z h i) :=
    mem_filter.mpr ⟨mem_univ _,swap G (center_link G (first h i))⟩
  have sz : A.card ≤ 2 := by
    have le : (nbr G univ (z h i)).card ≤ 3 :=
      (BKWThresholdAlternating.few G (z h i)).trans (degrees h i).2.2.1.le
    unfold A
    rw [card_erase_of_mem hy]
    omega
  obtain ⟨t,ht,miss⟩ := exists_mem_not_mem_of_card_lt_card
    (show (A.image C).card < R.card from lt_of_le_of_lt (card_image_le.trans sz) size)
  refine ⟨t,ht,?_⟩
  · intro a ha q eq
    have ne : a ≠ x i := by
      rintro rfl
      exact ((BKWMixedRestSet.member h).mp ha).2 (in_cover h i (by simp [points]))
    exact miss (mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,q⟩⟩,
      eq.symm⟩)

end MathPapers.Combinatorics.BKWMixedHoldLate
