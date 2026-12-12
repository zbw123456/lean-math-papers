import MathPapers.Combinatorics.BKWMixedTightSync

namespace MathPapers.Combinatorics.BKWMixedTightLocal
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedTightSync

def Values (h : Setting G b) (i : Idx G b) (r s p q : ℕ) (a F : Item n m → ℕ) :=
  F (.inl (z h i)) = r ∧ F (.inl (w h i)) = s ∧ F (.inr (e h i)) = p ∧
  F (.inr (f h i)) = q ∧ ∀ t ∈ cluster G (x i) (y i), F t = a t

theorem zw (h : Setting G b) (i j : Idx G b) : z h i ≠ w h j := by
  intro eq
  have a := (colors h i).2.2.1
  rw [eq,(colors h j).2.2.2] at a
  contradiction

theorem untouch (h : Setting G b) (i : Idx G b) :
    ¬ touch G (e h i) (f h i) := by
  have c := first h i
  have d := second h i
  have miss {v} (l : incident G v (e h i)) (k : incident G v (f h i)) : False := by
    rcases endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 l with rfl|rfl
    · exact far G d k
    · exact (endpoints G d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 k).elim
        c.2.2.1.symm (zw h i i)
  exact fun q => q.elim (miss (.inl rfl)) (miss (.inr rfl))

theorem ef (h : Setting G b) (i : Idx G b) : e h i ≠ f h i := by
  intro eq
  apply untouch h i
  rw [eq]
  exact .inl (.inl rfl)

theorem values (h : Setting G b) (i : Idx G b) (r s p q : ℕ) (a : Item n m → ℕ) :
    ∃ F, Values h i r s p q a F := by
  let F (t : Item n m) := if t = .inl (z h i) then r else if t = .inl (w h i) then s
    else if t = .inr (e h i) then p else if t = .inr (f h i) then q else a t
  refine ⟨F,by simp [F],by simp [F,(zw h i i).symm],by simp [F],by simp [F,(ef h i).symm],?_⟩
  intro t ht
  have a₁ : t ≠ .inl (z h i) := by rintro rfl; exact unused G (first h i) ht
  have a₂ : t ≠ .inl (w h i) := by
    rintro rfl
    simp [cluster,(second h i).2.2.1.symm,(second h i).2.2.2.1.symm] at ht
  have a₃ : t ≠ .inr (e h i) := by rintro rfl; exact row_out G (first h i) ht
  have a₄ : t ≠ .inr (f h i) := by
    rintro rfl
    simp [cluster,mem_bundle,far G (second h i)] at ht
  simp [F,a₁,a₂,a₃,a₄]

theorem internal (h : Setting G b) {i : Idx G b} {r s p q a F P}
    (good : Good h P i r s p q a) (v : Values h i r s p q a F)
    {t u} (ht : t ∈ cluster G (x i) (y i)) (hu : u ∈ pieces h i) (rel : conflict G t u) :
    F t ≠ F u := by
  obtain ⟨_,_,_,_,_,_,inj,_,xr,ys,ep,fq⟩ := good
  obtain ⟨zr,ws,ee,ff,old⟩ := v
  rw [old t ht]
  rcases (mem_pieces h i u).mp hu with rfl|rfl|rfl|rfl|k
  · rw [zr,BKWMixedForkCross.only_inner G ⟨b,h.side⟩ (first h i) ht rel]
    exact xr
  · have hh : t ∈ cluster G (y i) (x i) := by
      simpa only [cluster,pair_comm (y i) (x i),bundle_swap G (y i)] using ht
    rw [ws,BKWMixedForkCross.only_inner G ⟨b,h.side⟩ (second h i) hh rel]
    exact ys
  · rw [ee]; exact ep t ht (by rintro rfl; exact far G (first h i) rel)
  · rw [ff]; exact fq t ht (by rintro rfl; exact far G (second h i) rel)
  · rw [old u k]
    exact fun eq => BKWSevenPaint.no_self G u ((inj ht k eq) ▸ rel)

end MathPapers.Combinatorics.BKWMixedTightLocal
