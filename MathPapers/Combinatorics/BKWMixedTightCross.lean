import MathPapers.Combinatorics.BKWMixedTightInternal

namespace MathPapers.Combinatorics.BKWMixedTightCross
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal

theorem terminals (h : Setting G b) {i j : Idx G b} (neq : i ≠ j) {a c}
    (p : a ∈ points h i) (q : c ∈ points h j) (rel : linked G a c) :
    a = z h i ∨ a = w h i := by
  simp only [points,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl|p
  · have t := saturated G h.cap (first h i) rel
    have pin : c ∈ points h i := by rcases t with rfl|rfl <;> simp [points]
    exact (neq (point_unique h pin q)).elim
  · have t := saturated G h.cap (second h i) rel
    have pin : c ∈ points h i := by rcases t with rfl|rfl <;> simp [points]
    exact (neq (point_unique h pin q)).elim
  exact p

theorem cross (h : Setting G b) {i j : Idx G b} (neq : i ≠ j) {t u}
    (hi : t ∈ pieces h i) (hj : u ∈ pieces h j) (rel : conflict G t u) :
    (t = .inl (z h i) ∧ u = .inl (w h j)) ∨ (t = .inl (w h i) ∧ u = .inl (z h j)) := by
  rcases t with a|k <;> rcases u with c|l <;>
    simp only [pieces,inl_mem_disjSum,inr_mem_disjSum] at hi hj
  · have p := terminals h neq hi hj rel
    have q := terminals h neq.symm hj hi (swap G rel)
    have diff := h.side _ (mem_univ _) _ (mem_univ _) (show linked G a c from rel)
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · exact (diff ((colors h i).2.2.1.trans (colors h j).2.2.1.symm)).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    · exact (diff ((colors h i).2.2.2.trans (colors h j).2.2.2.symm)).elim
  · exact (neq (point_unique h hi (row_points h hj rel))).elim
  · exact (neq (point_unique h (row_points h hi rel) hj)).elim
  · have miss {v} (p : incident G v k) (q : incident G v l) : False :=
      neq (point_unique h (row_points h hi p) (row_points h hj q))
    exact (rel.2.elim (miss (.inl rfl)) (miss (.inr rfl))).elim

end MathPapers.Combinatorics.BKWMixedTightCross
