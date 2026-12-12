import MathPapers.Combinatorics.BKWMixedTenAssign

namespace MathPapers.Combinatorics.BKWMixedTenLeg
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

def Leg (h : Setting G b) (i : Idx G b) (a : Fin n) (k : Fin m) :=
  a ∈ rest h ∧ incident G a k ∧ (k ∈ leftArm h i ∨ k ∈ rightArm h i)

def Cross (h : Setting G b) (i : Idx G b) (k : Fin m) :=
  k ∈ leftArm h i ∧ k ∈ rightArm h i

theorem row {a c} (l : linked G a c) : ∃ k, incident G a k ∧ incident G c k := by
  obtain ⟨k,p⟩ := l
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨k,.inl rfl,.inr rfl⟩
  exact ⟨k,.inr rfl,.inl rfl⟩

theorem left (g : Cubic h i) {a} (p : a ∈ ports h i false) :
    ∃ k ∈ leftArm h i, Leg h i a k := by
  obtain ⟨t,l⟩ := mem_filter.mp p
  have out := (local_rest g).mp (mem_filter.mp t).1
  obtain ⟨k,u,v⟩ := row l
  have n : k ≠ e h i := by
    rintro rfl
    have d := first h i
    rcases endpoints G d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 v with rfl|rfl <;> simp [points] at out
  have q : k ∈ leftArm h i := mem_erase.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  exact ⟨k,q,(mem_filter.mp t).1,v,.inl q⟩

theorem right (g : Cubic h i) {a} (p : a ∈ ports h i true) :
    ∃ k ∈ rightArm h i, Leg h i a k := by
  obtain ⟨t,l⟩ := mem_filter.mp p
  have out := (local_rest g).mp (mem_filter.mp t).1
  obtain ⟨k,u,v⟩ := row l
  have n : k ≠ f h i := by
    rintro rfl
    have d := second h i
    rcases endpoints G d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 v with rfl|rfl <;> simp [points] at out
  have q : k ∈ rightArm h i := mem_erase.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  exact ⟨k,q,(mem_filter.mp t).1,v,.inr q⟩

theorem crossing (h : Setting G b) (i : Idx G b) (l : linked G (z h i) (w h i)) :
    ∃ k, Cross h i k := by
  obtain ⟨k,p,q⟩ := row l
  exact ⟨k,mem_erase.mpr ⟨by rintro rfl; exact (other h i).2 q,mem_filter.mpr ⟨mem_univ _,p⟩⟩,
    mem_erase.mpr ⟨by rintro rfl; exact (other h i).1 p,mem_filter.mpr ⟨mem_univ _,q⟩⟩⟩

variable {a c : Fin n} {k l : Fin m}

theorem leg_ends (g : Cubic h i) (p : Leg h i a k) (v : incident G c k) :
    c = a ∨ c = z h i ∨ c = w h i := by
  have out := (local_rest g).mp p.1
  rcases p.2.2 with r|r
  · have az : a ≠ z h i := by rintro rfl; simp [points] at out
    exact (endpoints G az p.2.1 (mem_filter.mp (mem_of_mem_erase r)).2 v).imp_right Or.inl
  have aw : a ≠ w h i := by rintro rfl; simp [points] at out
  exact (endpoints G aw p.2.1 (mem_filter.mp (mem_of_mem_erase r)).2 v).imp_right Or.inr

theorem leg_unique (g : Cubic h i) (p : Leg h i a k) (u : c ∈ rest h) (v : incident G c k) :
    c = a := by
  have out := (local_rest g).mp u
  rcases leg_ends g p v with d|rfl|rfl
  · exact d
  all_goals simp [points] at out

theorem cross_ends (p : Cross h i k) (v : incident G c k) : c = z h i ∨ c = w h i :=
  endpoints G (zw h i i) (mem_filter.mp (mem_of_mem_erase p.1)).2
    (mem_filter.mp (mem_of_mem_erase p.2)).2 v

theorem cross_miss (g : Cubic h i) (p : Cross h i k) (u : c ∈ rest h) : ¬ incident G c k := by
  intro v
  have out := (local_rest g).mp u
  rcases cross_ends p v with rfl|rfl <;> simp [points] at out

theorem leg_ne (g : Cubic h i) (p : Leg h i a k) (q : Leg h i c l) (d : a ≠ c) : k ≠ l :=
  fun eq => d (leg_unique g p q.1 (eq.symm ▸ q.2.1)).symm

theorem cover {S : Nodes m} (sz : S.card = 2) (p : k ∈ S) (q : l ∈ S) (d : k ≠ l) :
    S = {k,l} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset p (singleton_subset_iff.mpr q)) (by simp [sz,d])

end MathPapers.Combinatorics.BKWMixedTenLeg
