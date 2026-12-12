import MathPapers.Combinatorics.BKWMixedHoldLate

namespace MathPapers.Combinatorics.BKWMixedHoldSync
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

open BKWMixedRestChoice BKWMixedHoldLate BKWMixedCubePalette
theorem sync (h : Setting G b) (i : Idx G b) (flex : Flexible h i) (P : Item n m → Finset ℕ) (room : BKWMixedTightRoom.Room h P)
    (rob : Robust h i P) (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    ∃ r s p q : Idx G b → ℕ, ∃ a : Idx G b → Item n m → ℕ, ∃ C : Fin n → ℕ,
      Ready h P r C ∧
      (∀ i, Good h P i (r i) (s i) (p i) (q i) (a i)) ∧
      (∀ i j, linked G (w h i) (z h j) → s i ≠ r j) ∧
      ∀ i u, u ∈ rest h → linked G (w h i) u → s i ≠ C u := by
  have localPair (i : Idx G b) := BKWMixedTightChoice.pair (P (.inl (x i))) (P (.inl (y i)))
    (P (.inl (z h i))) (P (.inr (e h i))) (P (.inr (f h i)))
    (room i).1 (room i).2.1 (room i).2.2.1 (room i).2.2.2.2.1 (room i).2.2.2.2.2.1
  choose R hR u hu ur ok using localPair
  obtain ⟨C,memC,diffC,outC⟩ := flex P more R
  obtain ⟨t,ht,miss⟩ := BKWMixedHoldLate.reserve h i _ (room i).2.2.1 C
  let r := Function.update R i t
  have hr (j) : r j ∈ P (.inl (z h j)) := by
    by_cases q : j = i
    · subst j
      simpa [r] using ht
    simpa [r,q] using hR j
  have okC : Ready h P r C := by
    refine ⟨memC,diffC,?_⟩
    intro a ha j l
    by_cases k : j = i
    · subst j
      simpa [r] using (miss a ha (swap G l)).symm
    simpa [r,k] using outC a ha j k l
  choose s hs adj out using fun j => BKWMixedRestChoice.reserve h j _ (room j).2.2.2.1 r C
  have available (j) : ∃ p ∈ P (.inr (e h j)), ∃ q ∈ P (.inr (f h j)), p ≠ r j ∧ q ≠ s j ∧
      4 ≤ ((((P (.inl (x j))).erase (r j)).erase p) ∪ (((P (.inl (y j))).erase (s j)).erase q)).card := by
    by_cases k : j = i
    · subst j
      exact rob (r i) (s i)
    obtain ⟨q,hq,qs,wide⟩ := ok j (s j)
    exact ⟨u j,hu j,q,hq,by simpa [r,k] using ur j,qs,by simpa [r,k] using wide⟩
  choose p hp q hq pr qs wide using available
  have pick (i : Idx G b) := BKWMixedTightChoice.clique (cluster G (x i) (y i)) P
    (x := .inl (x i)) (y := .inl (y i))
    (by rw [cluster_card G (ne i),(mem i).2.2]) (by simp [cluster]) (by simp [cluster])
    (by simpa using ne i) (room i).2.2.2.2.2.2 (room i).1 (room i).2.1
    (r i) (s i) (p i) (q i) (wide i)
  choose a ha using pick
  exact ⟨r,s,p,q,a,C,okC,fun i => ⟨hr i,hs i,hp i,hq i,pr i,qs i,ha i⟩,adj,out⟩

end MathPapers.Combinatorics.BKWMixedHoldSync
