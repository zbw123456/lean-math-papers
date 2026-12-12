import MathPapers.Combinatorics.BKWMixedCubeBatch

namespace MathPapers.Combinatorics.BKWMixedCubePalette
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch BKWMixedChainRoom

theorem preserved (g : Cubic h i) (L : Item n m → List ℕ) {U V c}
    (ok : Protect h i L U V c) (t : Table n m ℕ)
    (keep : ∀ k, Sum.inr k ∈ arms h i → entry t (.inr k) = some (c k)) :
    U ⊆ (free G L (base h) t (.inr (e h i))).toFinset ∧
    V ⊆ (free G L (base h) t (.inr (f h i))).toFinset := by
  obtain ⟨_,_,u,v,_,⟨_,l⟩,⟨_,r⟩⟩ := ok
  have guard {a d p k} (edge : Corner G d a p k) (out : ∀ j, Sum.inr j ∈ base h → ¬ incident G a j)
      {W : Finset ℕ} (sub : W ⊆ (L (.inr k)).toFinset)
      (avoid : ∀ j ∈ arm G p k, c j ∉ W)
      (inc : ∀ j ∈ arm G p k, Sum.inr j ∈ arms h i) :
      W ⊆ (free G L (base h) t (.inr k)).toFinset := by
    rw [free_set]
    intro o ho
    refine mem_sdiff.mpr ⟨sub ho,?_⟩
    intro q
    obtain ⟨s,hs,clr⟩ := mem_biUnion.mp q
    obtain ⟨m,hit⟩ := mem_filter.mp hs
    obtain ⟨j,rfl,_⟩ := old h m
    have meet {v} (i₀ : incident G v k) (j₀ : incident G v j) : incident G p j := by
      rcases endpoints G edge.2.2.2.1 edge.2.2.2.2.1 edge.2.2.2.2.2 i₀ with rfl|rfl
      · exact (out _ m j₀).elim
      exact j₀
    have jp : incident G p j := hit.2.elim (meet (.inl rfl)) (meet (.inr rfl))
    have hj : j ∈ arm G p k := mem_erase.mpr ⟨hit.1.symm,mem_filter.mpr ⟨mem_univ _,jp⟩⟩
    rw [keep j (inc j hj)] at clr
    have same : o = c j := by simpa using clr
    exact avoid j hj (same ▸ ho)
  exact ⟨guard (first h i) (fun _ q => (active h i q).1) u (fun _ p => (l _ p).2)
    (fun _ p => (separate g).mpr (.inl p)),
    guard (second h i) (fun _ q => (active h i q).2) v (fun _ p => (r _ p).2)
    (fun _ p => (separate g).mpr (.inr p))⟩

def Robust (h : Setting G b) (i : Idx G b) (P : Item n m → Finset ℕ) :=
  ∀ r s, ∃ p ∈ P (.inr (e h i)), ∃ q ∈ P (.inr (f h i)), p ≠ r ∧ q ≠ s ∧
    4 ≤ ((((P (.inl (x i))).erase r).erase p) ∪ (((P (.inl (y i))).erase s).erase q)).card

theorem unchanged (h : Setting G b) (L : Item n m → List ℕ) (t : Table n m ℕ) (i : Idx G b)
    {k} (p : k ∈ cluster G (x i) (y i)) :
    (free G L (base h) t k).toFinset = (L k).toFinset := by
  rw [free_set]
  simp [seen,BKWMixedTightRoom.clear h i p]

theorem prepare (g : Cubic h i) (L : Item n m → List ℕ) (s : Supply L) :
    ∃ t, valid G L (base h) t ∧ Robust h i (fun k => (free G L (base h) t k).toFinset) := by
  obtain ⟨U,V,c,ok⟩ := BKWMixedCubeReserve.protect g L s
  obtain ⟨t,a,b⟩ := complete g L s ok
  obtain ⟨left,right⟩ := preserved g L ok t b
  refine ⟨t,a,?_⟩
  intro r w
  dsimp only
  rw [unchanged h L t i (show Sum.inl (x i) ∈ cluster G (x i) (y i) by simp [cluster]),
    unchanged h L t i (show Sum.inl (y i) ∈ cluster G (x i) (y i) by simp [cluster])]
  obtain ⟨p,hp,q,hq,k⟩ := BKWMixedCubePair.actual _ _ _ _ (s.1 _) (s.1 _)
    ok.1 ok.2.1 ok.2.2.2.2.1 r w
  exact ⟨p,left hp,q,right hq,k⟩

end MathPapers.Combinatorics.BKWMixedCubePalette
