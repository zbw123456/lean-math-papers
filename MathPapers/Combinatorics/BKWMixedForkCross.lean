import MathPapers.Combinatorics.BKWMixedForkRoom

namespace MathPapers.Combinatorics.BKWMixedForkCross
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerRoom BKWMixedForkShape

theorem no_link (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) {a b} (ha : a=x ∨ a=y)
    (hb : b=u ∨ b=v) : ¬ linked G a b := by
  intro l
  rcases ha with rfl|rfl
  · rcases hb with rfl|rfl
    · have h₁ := swap G h.1.1
      have h₂ := center_link G h.1
      have h₃ := center_link G h.2.1
      have h₄ := swap G h.2.1.1
      obtain ⟨s,t⟩ := bp
      have diff {i j} (k : linked G i j) := t i (mem_univ _) j (mem_univ _) k
      have a₁ := diff h₁
      have a₂ := diff h₂
      have a₃ := diff h₃
      have a₄ := diff h₄
      have a₅ := diff l
      cases eq : s z <;> simp [eq] at a₂ a₃ <;> simp [a₂,a₃] at a₁ a₄ <;> simp [a₁,a₄] at a₅
    · exact (saturated G cap h.2.1 (swap G l)).elim (leaf_ne G cap h) h.1.2.2.1
  rcases hb with rfl|rfl
  · exact (saturated G cap h.1 l).elim (leaf_ne G cap h).symm h.2.1.2.2.1
  · exact (saturated G cap h.1 l).elim (leaf_inner G bp h).symm h.2.1.2.2.2.1

theorem apart (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) :
    Disjoint (cluster G y x) (cluster G v u) := by
  apply disjoint_left.mpr
  rintro (a|a) i j
  · exact separate G cap bp h (Or.symm (by simpa [cluster] using i))
      (Or.symm (by simpa [cluster] using j)) rfl
  · have l := (mem_bundle G).mp (inr_mem_disjSum.mp i)
    have r := (mem_bundle G).mp (inr_mem_disjSum.mp j)
    exact separate G cap bp h (endpoints G (Ne.symm (corner_ne G h.1)) l.2 l.1 r.1) (Or.inr rfl) rfl

theorem independent (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) {i j}
    (hi : i ∈ cluster G y x) (hj : j ∈ cluster G v u) : ¬ conflict G i j := by
  intro rel
  rcases i with a|p <;> rcases j with b|q <;> simp only [cluster,inl_mem_disjSum,inr_mem_disjSum,
    mem_insert,mem_singleton,mem_bundle] at hi hj
  · exact no_link G cap bp h hi.symm hj.symm rel
  · exact separate G cap bp h hi.symm (endpoints G (corner_ne G h.2.1).symm hj.2 hj.1 rel) rfl
  · exact separate G cap bp h (endpoints G (corner_ne G h.1).symm hi.2 hi.1 rel) hj.symm rfl
  · have link (w) (a : incident G w p) (b : incident G w q) : False :=
      separate G cap bp h (endpoints G (corner_ne G h.1).symm hi.2 hi.1 a)
        (endpoints G (corner_ne G h.2.1).symm hj.2 hj.1 b) rfl
    exact rel.2.elim (link _ (Or.inl rfl)) (link _ (Or.inr rfl))

theorem off (G : Multi n m) (bp : Bip G) {x y u v z e f}
    (h : Fork G x y u v z e f) {i} (hi : i ∈ cluster G y x) : ¬ conflict G i (.inr f) := by
  have miss (a) (k : a=x ∨ a=y) (j : incident G a f) : False := by
    rcases endpoints G h.2.1.2.2.2.1 h.2.1.2.2.2.2.1 h.2.1.2.2.2.2.2 j with rfl|rfl <;>
      rcases k with rfl|rfl
    · exact leaf_inner G bp h rfl
    · exact h.2.2 rfl
    · exact h.1.2.2.1 rfl
    · exact h.1.2.2.2.1 rfl
  intro rel
  rcases i with a|p
  · exact miss _ (Or.symm (by simpa [cluster] using hi)) rel
  · have r := (mem_bundle G).mp (inr_mem_disjSum.mp hi)
    have inc {w} (k : incident G w p) := endpoints G (corner_ne G h.1).symm r.2 r.1 k
    exact rel.2.elim (miss _ (inc (.inl rfl))) (miss _ (inc (.inr rfl)))

theorem only_inner (G : Multi n m) (bp : Bip G) {x y z e} (c : Corner G x y z e)
    {i} (hi : i ∈ cluster G y x) (rel : conflict G i (.inl z)) : i = .inl y := by
  rcases i with a|p
  · have h : a=y ∨ a=x := by simpa [cluster] using hi
    rcases h with rfl|rfl
    · rfl
    · exact (far_center G bp c rel).elim
  · exact (BKWMixedForkShape.outside G c rel hi).elim

end MathPapers.Combinatorics.BKWMixedForkCross
