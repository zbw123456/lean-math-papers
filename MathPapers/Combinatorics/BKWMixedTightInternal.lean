import MathPapers.Combinatorics.BKWMixedTightLocal

namespace MathPapers.Combinatorics.BKWMixedTightInternal
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal

theorem member (h : Setting G b) {i : Idx G b} {r s p q a F P}
    (good : Good h P i r s p q a) (v : Values h i r s p q a F)
    {t} (ht : t ∈ pieces h i) : F t ∈ P t := by
  obtain ⟨hr,hs,hp,hq,_,_,_,ha,_⟩ := good
  obtain ⟨zr,ws,ee,ff,old⟩ := v
  rcases (mem_pieces h i t).mp ht with rfl|rfl|rfl|rfl|k
  · rw [zr]; exact hr
  · rw [ws]; exact hs
  · rw [ee]; exact hp
  · rw [ff]; exact hq
  · rw [old t k]; exact ha _ k

theorem other (h : Setting G b) (i : Idx G b) :
    ¬ incident G (z h i) (f h i) ∧ ¬ incident G (w h i) (e h i) := by
  have c := first h i
  have d := second h i
  exact ⟨fun k => (endpoints G d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 k).elim
    c.2.2.1.symm (zw h i i),fun k => (endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 k).elim
    d.2.2.1.symm (zw h i i).symm⟩

theorem proper (h : Setting G b) {i : Idx G b} {r s p q a F P}
    (good : Good h P i r s p q a) (v : Values h i r s p q a F)
    (link : linked G (w h i) (z h i) → s ≠ r) {t u}
    (ht : t ∈ pieces h i) (hu : u ∈ pieces h i) (rel : conflict G t u) : F t ≠ F u := by
  by_cases t₀ : t ∈ cluster G (x i) (y i)
  · exact BKWMixedTightLocal.internal h good v t₀ hu rel
  by_cases u₀ : u ∈ cluster G (x i) (y i)
  · exact (BKWMixedTightLocal.internal h good v u₀ ht (flip_conflict G rel)).symm
  obtain ⟨_,_,_,_,pr,qs,_⟩ := good
  obtain ⟨zr,ws,ee,ff,_⟩ := v
  have options (k) (a : k ∈ pieces h i) (d : k ∉ cluster G (x i) (y i)) :
      k = .inl (z h i) ∨ k = .inl (w h i) ∨ k = .inr (e h i) ∨ k = .inr (f h i) := by
    simpa [d] using (mem_pieces h i k).mp a
  have ne : t ≠ u := by rintro rfl; exact BKWSevenPaint.no_self G _ rel
  rcases options t ht t₀ with rfl|rfl|rfl|rfl <;>
    rcases options u hu u₀ with rfl|rfl|rfl|rfl
  · contradiction
  · rw [zr,ws]; exact (link (swap G rel)).symm
  · rw [zr,ee]; exact pr.symm
  · exact ((other h i).1 rel).elim
  · rw [ws,zr]; exact link rel
  · contradiction
  · exact ((other h i).2 rel).elim
  · rw [ws,ff]; exact qs.symm
  · rw [ee,zr]; exact pr
  · exact ((other h i).2 rel).elim
  · contradiction
  · exact (untouch h i rel.2).elim
  · exact ((other h i).1 rel).elim
  · rw [ff,ws]; exact qs
  · exact (untouch h i (flip_conflict G rel).2).elim
  · contradiction

end MathPapers.Combinatorics.BKWMixedTightInternal
