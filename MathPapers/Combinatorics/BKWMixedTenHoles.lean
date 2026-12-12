import MathPapers.Combinatorics.BKWMixedTenBank

namespace MathPapers.Combinatorics.BKWMixedTenHoles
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

open BKWMixedTenBank

theorem single (g : Cubic h i) {a t} (p : a ∈ bank h t) :
    ∃! c, c ∈ insert (endpt h i (!t)) (bank h (!t)) ∧ ¬ linked G a c := by
  let S := insert (endpt h i (!t)) (bank h (!t))
  have miss : endpt h i (!t) ∉ bank h (!t) :=
    fun m => (outside g _).2 (mem_filter.mp m).1
  have size : (S \ nbr G univ a).card = 1 := by
    have le := BKWMixedTenBank.sub g p
    have width' : (bank h (!t)).card = 3 := width g _
    rw [card_sdiff le,three g (fun _ => thin g (mem_filter.mp p).1)]
    rw [card_insert_of_not_mem miss,width']
  obtain ⟨c,q⟩ := card_eq_one.mp size
  have iff (v) : (v ∈ S ∧ ¬ linked G a v) ↔ v = c := by
    simpa [nbr] using (show v ∈ S \ nbr G univ a ↔ v ∈ ({c} : Nodes n) by rw [q])
  exact ⟨c,(iff c).mpr rfl,fun _ k => (iff _).mp k⟩

theorem port (g : Cubic h i) {a c t} (p : a ∈ bank h t) (q : c ∈ bank h (!t))
    (l : ¬ linked G a c) : a ∈ ports h i t := by
  refine mem_filter.mpr ⟨p,?_⟩
  by_contra neg
  have eq := (single g p).unique (y₁:=c) ⟨mem_insert_of_mem q,l⟩
    ⟨mem_insert_self _ _,fun k => neg (swap G k)⟩
  exact (outside g _).2 (eq ▸ (mem_filter.mp q).1)

theorem hole (g : Cubic h i) {a t} (p : a ∈ ports h i t) :
    ∃ c ∈ ports h i (!t), ¬ linked G a c := by
  obtain ⟨q,l⟩ := mem_filter.mp p
  obtain ⟨c,⟨k,m⟩,_⟩ := single g q
  have kc := (mem_insert.mp k).resolve_left (by rintro rfl; exact m (swap G l))
  exact ⟨c,port g kc (by simpa using q) (fun u => m (swap G u)),m⟩

theorem distinct (g : Cubic h i) {a c u v t} (p : a ∈ ports h i t) (q : c ∈ ports h i t)
    (r : u ∈ ports h i (!t)) (ac : a ≠ c) (au : ¬ linked G a u) (cv : ¬ linked G c v) :
    u ≠ v := by
  rintro rfl
  apply ac
  apply (single g (mem_filter.mp r).1).unique
  · exact ⟨mem_insert_of_mem (by simpa using (mem_filter.mp p).1),fun l => au (swap G l)⟩
  exact ⟨mem_insert_of_mem (by simpa using (mem_filter.mp q).1),fun l => cv (swap G l)⟩

end MathPapers.Combinatorics.BKWMixedTenHoles
