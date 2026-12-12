import MathPapers.Combinatorics.BKWMixedForkChoice

namespace MathPapers.Combinatorics.BKWMixedForkShape
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerRoom BKWMixedCornerShape

def Fork (G : Multi n m) (x y u v z : Fin n) (e f : Fin m) :=
  Corner G x y z e ∧ Corner G u v z f ∧ y ≠ v

def block (G : Multi n m) (x y u v z : Fin n) (e f : Fin m) : Active n m :=
  insert (.inl z) (zone G x y e ∪ zone G u v f)

theorem swap_fork (G : Multi n m) {x y u v z e f} (h : Fork G x y u v z e f) :
    Fork G u v x y z f e := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem swap_block (G : Multi n m) (x y u v z e f) :
    block G x y u v z e f = block G u v x y z f e := by simp [block,union_comm]

theorem center_link (G : Multi n m) {x y z e} (c : Corner G x y z e) :
    linked G y z := shared_link G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

theorem sep_rows (G : Multi n m) {x y u v z e f} (h : Fork G x y u v z e f) : e ≠ f := by
  rintro rfl
  exact (endpoints G h.1.2.2.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2 h.2.1.2.2.2.2.1).elim
    h.2.2.symm h.2.1.2.2.2.1

theorem outside (G : Multi n m) {x y z e} (c : Corner G x y z e) {f}
    (i : incident G z f) : Sum.inr f ∉ cluster G y x := by
  intro a
  obtain ⟨p,q⟩ := (mem_bundle G).mp (inr_mem_disjSum.mp a)
  exact (endpoints G (corner_ne G c) p q i).elim c.2.2.2.1.symm c.2.2.1.symm

theorem far_center (G : Multi n m) (bp : Bip G) {x y z e} (c : Corner G x y z e) :
    ¬ linked G x z := no_triangle G bp (swap G c.1) (center_link G c)

theorem leaf_inner (G : Multi n m) (bp : Bip G) {x y u v z e f} (h : Fork G x y u v z e f) :
    x ≠ v := by
  rintro rfl
  exact far_center G bp h.1 (center_link G h.2.1)

theorem leaf_ne (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v z e f}
    (h : Fork G x y u v z e f) : x ≠ u := by
  rintro rfl
  have b := pair_bound G cap (corner_ne G h.1).symm (corner_ne G h.2.1).symm h.2.2
  have a : mult G x y = 2 := (congrArg Finset.card (bundle_swap G x y)).trans h.1.2.1
  have t : mult G x v = 2 := (congrArg Finset.card (bundle_swap G x v)).trans h.2.1.2.1
  omega

theorem separate (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) {a b} (ha : a=x ∨ a=y)
    (hb : b=u ∨ b=v) : a ≠ b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact leaf_ne G cap h
  · exact leaf_inner G bp h
  · exact (leaf_inner G bp (swap_fork G h)).symm
  · exact h.2.2

theorem saturated (G : Multi n m) (cap : maxDegree G ≤ 3) {x y z e}
    (c : Corner G x y z e) {w} (k : linked G y w) : w=x ∨ w=z := by
  have outside : e ∉ bundle G y x := by simp [mem_bundle,far G c]
  have sub : insert e (bundle G y x) ⊆ BKWCut.star G y :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,c.2.2.2.2.1⟩) (filter_subset ..)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_not_mem outside]
    change (BKWCut.star G y).card ≤ mult G y x + 1
    rw [c.2.1]
    exact (star_le G y).trans cap)
  have hit : ∃ f, incident G y f ∧ incident G w f := by
    obtain ⟨f,h⟩ := k
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨f,.inl a.symm,.inr b.symm⟩
    · exact ⟨f,.inr b.symm,.inl a.symm⟩
  obtain ⟨f,a,b⟩ := hit
  have mem : f ∈ insert e (bundle G y x) := eq.symm ▸ (show f ∈ BKWCut.star G y from
    mem_filter.mpr ⟨mem_univ _,a⟩)
  have ne : w ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G _ k
  rcases mem_insert.mp mem with rfl|m
  · exact .inr ((endpoints G c.2.2.2.1 a c.2.2.2.2.2 b).resolve_left ne)
  · exact .inl ((endpoints G (corner_ne G c) a ((mem_bundle G).mp m).2 b).resolve_left ne)

end MathPapers.Combinatorics.BKWMixedForkShape
