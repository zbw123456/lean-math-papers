import MathPapers.Combinatorics.BKWMixedTightCross

namespace MathPapers.Combinatorics.BKWMixedTightPaste
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
  BKWMixedCornerLocal BKWMixedChainRoom

theorem glue (h : Setting G b) (A : Idx G b → Item n m → ℕ) :
    ∃ F : Item n m → ℕ, ∀ i t, t ∈ pieces h i → F t = A i t := by
  let F (t) := if p : t ∈ region h then A (mem_biUnion.mp p).choose t else 0
  refine ⟨F,?_⟩
  intro i t ht
  have p : t ∈ region h := mem_biUnion.mpr ⟨i,mem_univ _,ht⟩
  have eq := piece_unique h (mem_biUnion.mp p).choose_spec.2 ht
  unfold F
  rw [dif_pos p]
  exact congrArg (fun j => A j t) eq

theorem fill (h : Setting G b) (P : Item n m → Finset ℕ) (room : BKWMixedTightRoom.Room h P) :
    Local G (region h) P := by
  obtain ⟨r,s,p,q,a,good,adj⟩ := sync h P room
  choose A v using fun i => values h i (r i) (s i) (p i) (q i) (a i)
  obtain ⟨F,agree⟩ := glue h A
  refine ⟨F,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    rw [agree i t hi]
    exact member h (good i) (v i) hi
  intro t ht u hu rel
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
  rw [agree i t hi,agree j u hj]
  by_cases eq : i = j
  · subst j
    exact proper h (good i) (v i) (adj i i) hi hj rel
  rcases BKWMixedTightCross.cross h eq hi hj rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [(v i).1,(v j).2.1]; exact (adj j i (swap G rel)).symm
  · rw [(v i).2.1,(v j).1]; exact adj i j rel

end MathPapers.Combinatorics.BKWMixedTightPaste
