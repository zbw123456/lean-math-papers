import MathPapers.Combinatorics.BKWMixedCornerTransfer

namespace MathPapers.Combinatorics.BKWMixedCornerShape
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainReduction

def Full (G : Multi n m) := ∀ x y z e, Corner G x y z e → d G z = 3

def Separated (G : Multi n m) := ∀ x y z e, Corner G x y z e →
  d G z = 3 ∧ ∀ w, z ≠ w → mult G z w ≤ 1

theorem pair_bound (G : Multi n m) (cap : maxDegree G ≤ 3) {a b c}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : mult G a b + mult G a c ≤ 3 := by
  have dis : Disjoint (bundle G a b) (bundle G a c) := by
    refine disjoint_left.mpr ?_
    intro e h k
    obtain ⟨i,j⟩ := (mem_bundle G).mp h
    exact (endpoints G ab i j ((mem_bundle G).mp k).2).elim ac.symm bc.symm
  have inc : bundle G a b ∪ bundle G a c ⊆ BKWCut.star G a :=
    union_subset (filter_subset ..) (filter_subset ..)
  have := card_le_card inc
  rw [card_union_of_disjoint dis] at this
  exact this.trans ((star_le G a).trans cap)

theorem separated (G : Multi n m) (cap : maxDegree G ≤ 3) (free : Clear G)
    (full : Full G) : Separated G := by
  intro x y z e c
  refine ⟨full _ _ _ _ c,?_⟩
  intro w zw
  have yx := corner_ne G c
  have yz := c.2.2.2.1
  have xz := c.2.2.1
  have yx2 := c.2.1
  have sym (a b) : mult G a b = mult G b a := congrArg Finset.card (bundle_swap G a b)
  by_cases wy : w = y
  · subst w
    have := pair_bound G cap yx yz xz
    rw [sym z y]
    omega
  by_cases xw : x = w
  · subst w
    have := pair_bound G cap yx.symm xz yz
    rw [sym x y] at this
    rw [sym z x]
    omega
  have one : 1 ≤ mult G z y :=
    card_pos.mpr ⟨e,(mem_bundle G).mpr ⟨c.2.2.2.2.2,c.2.2.2.2.1⟩⟩
  have := pair_bound G cap zw yz.symm wy
  by_contra neg
  have two : mult G z w = 2 := by omega
  obtain ⟨f,h⟩ := card_pos.mp (show 0 < (bundle G z w).card from by
    change 0 < mult G z w; omega)
  obtain ⟨i,j⟩ := (mem_bundle G).mp h
  exact free x y w z e ⟨c,⟨shared_link G zw i j,two,wy,yz.symm,c.2.2.2.2.2,c.2.2.2.2.1⟩,xw⟩

theorem clear (G : Multi n m) (sep : Separated G) : Clear G := by
  intro x y u v e h
  have := (sep x y v e h.1).2 u (corner_ne G h.2.1)
  have := h.2.1.2.1
  omega

end MathPapers.Combinatorics.BKWMixedCornerShape
