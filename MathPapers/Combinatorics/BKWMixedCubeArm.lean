import MathPapers.Combinatorics.BKWMixedCubeShape

namespace MathPapers.Combinatorics.BKWMixedCubeArm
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

theorem to_z (g : Cubic h i) {a} (p : a ∈ rest h) (s : b a = false) : linked G a (z h i) := by
  have miss := (local_rest g).mp p
  have no : ¬ linked G a (y i) := by
    intro q
    rcases saturated G h.cap (second h i) (swap G q) with rfl|rfl <;> exact miss (by simp [points])
  exact adjacent g p no (by rw [s]; exact (mem i).2.1) (by rw [s]; exact (colors h i).2.2.1)
    (disjoint_yz h i i).symm

theorem to_w (g : Cubic h i) {a} (p : a ∈ rest h) (s : b a = true) : linked G a (w h i) := by
  have miss := (local_rest g).mp p
  have no : ¬ linked G a (x i) := by
    intro q
    rcases saturated G h.cap (first h i) (swap G q) with rfl|rfl <;> exact miss (by simp [points])
  exact adjacent g p no (by rw [s]; exact (mem i).1) (by rw [s]; exact (colors h i).2.2.2)
    (disjoint_xw h i i).symm

theorem gap (g : Cubic h i) : ¬ linked G (z h i) (w h i) := by
  let A := (rest h).filter (fun a => b a = false)
  have size : A.card = 2 := two g false
  have notA {a} (t : a ∈ points h i) : a ∉ A :=
    fun p => (local_rest g).mp (mem_filter.mp p).1 t
  intro l
  have sub : insert (x i) (insert (w h i) A) ⊆ nbr G univ (z h i) := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,swap G (center_link G (first h i))⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,l⟩) ?_)
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,swap G (to_z g (mem_filter.mp ha).1 (mem_filter.mp ha).2)⟩
  have le := card_le_card sub
  have nw : w h i ∉ A := notA (by simp [points])
  have nx : x i ∉ A := notA (by simp [points])
  rw [card_insert_of_not_mem (by simp [nx,disjoint_xw h i i]),card_insert_of_not_mem nw,
    size,three g (h.sep _ _ _ _ (first h i)).2] at le
  omega

def arm (G : Multi n m) (a : Fin n) (k : Fin m) := (BKWCut.star G a).erase k

theorem size (g : Cubic h i) {a t} (p : incident G a t) : (arm G a t).card = 2 := by
  unfold arm
  rw [card_erase_of_mem (show t ∈ BKWCut.star G a from mem_filter.mpr ⟨mem_univ _,p⟩)]
  change d G a - 1 = 2
  rw [g.reg]

theorem fresh (_g : Cubic h i) {a c v t k} (p : Corner G a c v t) (r : k ∈ arm G v t) :
    ¬ incident G c k ∧ ¬ incident G a k := by
  have vk := (mem_filter.mp (mem_of_mem_erase r)).2
  constructor
  · intro j
    have low := (h.sep _ _ _ _ p).2 _ p.2.2.2.1.symm
    exact (mem_erase.mp r).1 (card_le_one.mp low k ((mem_bundle G).mpr ⟨vk,j⟩) t
      ((mem_bundle G).mpr ⟨p.2.2.2.2.2,p.2.2.2.2.1⟩))
  · intro j
    exact far_center G ⟨b,h.side⟩ p (shared_link G p.2.2.1 j vk)

theorem split (g : Cubic h i) {k l} (p : k ∈ arm G (z h i) (e h i))
    (q : l ∈ arm G (w h i) (f h i)) {a} (r : incident G a k) (s : incident G a l) : False := by
  have zk := (mem_filter.mp (mem_of_mem_erase p)).2
  have wl := (mem_filter.mp (mem_of_mem_erase q)).2
  have az : a ≠ z h i := by rintro rfl; exact gap g (shared_link G (zw h i i) s wl)
  have aw : a ≠ w h i := by rintro rfl; exact gap g (shared_link G (zw h i i) zk r)
  have d := h.side _ (mem_univ _) _ (mem_univ _) (shared_link G az r zk)
  have u := h.side _ (mem_univ _) _ (mem_univ _) (shared_link G aw s wl)
  rw [(colors h i).2.2.1] at d
  rw [(colors h i).2.2.2] at u
  cases t : b a <;> simp [t] at d u

end MathPapers.Combinatorics.BKWMixedCubeArm
