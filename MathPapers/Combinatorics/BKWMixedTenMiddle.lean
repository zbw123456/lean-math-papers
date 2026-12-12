import MathPapers.Combinatorics.BKWMixedTenLeg

namespace MathPapers.Combinatorics.BKWMixedTenMiddle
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
open BKWBalancedOrder BKWMixedHoldArm BKWMixedTenShape
open BKWMixedTenBank BKWMixedTenTriple BKWMixedTenLeg BKWMixedTenAssign
  BKWMixedChainRoom BKWMixedCubePalette BKWSevenBatch

noncomputable def inner (h : Setting G b) (i : Idx G b) := base h \ arms h i
noncomputable def avail (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ)
    (v : Table n m ℕ) (u : Item n m) := (free G L (inner h i) v u).toFinset

theorem clear (h : Setting G b) (i : Idx G b) {k} (p : Sum.inr k ∈ inner h i) :
    ¬ incident G (z h i) k ∧ ¬ incident G (w h i) k := by
  obtain ⟨q,r⟩ := mem_sdiff.mp p
  have act := active h i q
  exact ⟨fun a => r ((fixed_rows h i).mpr (.inl (mem_erase.mpr
    ⟨by rintro rfl; exact act.1 (first h i).2.2.2.2.1,mem_filter.mpr ⟨mem_univ _,a⟩⟩))),
    fun a => r ((fixed_rows h i).mpr (.inr (mem_erase.mpr
    ⟨by rintro rfl; exact act.2 (second h i).2.2.2.2.1,mem_filter.mpr ⟨mem_univ _,a⟩⟩)))⟩

theorem low (h : Setting G b) (i : Idx G b) (a : Fin n) :
    (neighbors G (inner h i) (.inl a)).card ≤ 3 := by
  have sub : neighbors G (inner h i) (.inl a) ⊆ (∅ : Nodes n).disjSum (BKWCut.star G a) := by
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨i,rfl,_⟩ := old h (mem_sdiff.mp p).1
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,q⟩)
  have size := card_le_card sub
  rw [card_disjSum,card_empty,zero_add] at size
  exact size.trans ((star_le G a).trans h.cap)

variable {a : Fin n} {k : Fin m}
theorem small (p : Leg h i a k) :
    (neighbors G (inner h i) (.inl a)).card ≤ 2 := by
  have sub : neighbors G (inner h i) (.inl a) ⊆ (∅ : Nodes n).disjSum ((BKWCut.star G a).erase k) := by
    intro t ht
    obtain ⟨u,q⟩ := mem_filter.mp ht
    obtain ⟨j,rfl,_⟩ := old h (mem_sdiff.mp u).1
    exact inr_mem_disjSum.mpr (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_sdiff.mp u).2 ((fixed_rows h i).mpr p.2.2),mem_filter.mpr ⟨mem_univ _,q⟩⟩)
  have size := card_le_card sub
  have mem : k ∈ BKWCut.star G a := mem_filter.mpr ⟨mem_univ _,p.2.1⟩
  rw [card_disjSum,card_empty,zero_add,card_erase_of_mem mem] at size
  exact size.trans (Nat.sub_le_sub_right ((star_le G a).trans h.cap) 1)

theorem leg (g : Cubic h i) (p : Leg h i a k) :
    (neighbors G (inner h i) (.inr k)).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (small p)
  intro t ht
  obtain ⟨u,q⟩ := mem_filter.mp ht
  obtain ⟨j,rfl,_⟩ := old h (mem_sdiff.mp u).1
  have act := clear h i u
  have hit {c} (ck : incident G c k) (cj : incident G c j) : incident G a j := by
    rcases leg_ends g p ck with rfl|rfl|rfl
    · exact cj
    · exact (act.1 cj).elim
    exact (act.2 cj).elim
  exact mem_filter.mpr ⟨u,q.2.elim (hit (.inl rfl)) (hit (.inr rfl))⟩

theorem common (p : Cross h i k) : neighbors G (inner h i) (.inr k) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  obtain ⟨u,q⟩ := mem_filter.mp ht
  obtain ⟨j,rfl,_⟩ := old h (mem_sdiff.mp u).1
  have act := clear h i u
  have hit {c} (ck : incident G c k) (cj : incident G c j) : False := by
    rcases cross_ends p ck with rfl|rfl
    · exact act.1 cj
    exact act.2 cj
  exact q.2.elim (hit (.inl rfl)) (hit (.inr rfl))

end MathPapers.Combinatorics.BKWMixedTenMiddle
