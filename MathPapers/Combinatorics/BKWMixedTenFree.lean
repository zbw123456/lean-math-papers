import MathPapers.Combinatorics.BKWMixedTenPlan

namespace MathPapers.Combinatorics.BKWMixedTenFree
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
open BKWMixedTenMiddle
variable {L : Item n m → List ℕ} {v : Table n m ℕ} {U V : Finset ℕ} {c : Fin m → ℕ}
open BKWMixedTenPlan

open scoped Classical
variable {a : Fin n} {k : Fin m}

noncomputable def after (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ)
    (v : Table n m ℕ) (c : Fin m → ℕ) (a : Fin n) : Finset ℕ := by
  classical
  exact (avail h i L v (.inl a)).filter (fun t => ∀ k, Leg h i a k → t ≠ c k)

theorem works (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (v : Table n m ℕ)
    (c : Fin m → ℕ) (ok : Correct h (after h i L v c)) : Works h i L v c := by
  refine ⟨_,ok,?_⟩
  intro a ha t ht
  unfold after at ht
  exact mem_filter.mp ht

theorem single (g : Cubic h i) (p : Leg h i a k) {j} (q : Leg h i a j) : k = j := by
  have out := (local_rest g).mp p.1
  have le := BKWMixedHoldCount.single h i (a:=a) (by rintro rfl; simp [points] at out)
    (by rintro rfl; simp [points] at out)
  exact Sum.inr.inj (card_le_one.mp le _
    (mem_filter.mpr ⟨(fixed_rows h i).mpr p.2.2,p.2.1⟩) _
    (mem_filter.mpr ⟨(fixed_rows h i).mpr q.2.2,q.2.1⟩))

theorem erase (g : Cubic h i) (p : Leg h i a k) (L : Item n m → List ℕ)
    (v : Table n m ℕ) (c : Fin m → ℕ) :
    after h i L v c a = (avail h i L v (.inl a)).erase (c k) := by
  ext t
  unfold after
  rw [mem_filter,mem_erase]
  exact ⟨fun z => ⟨z.2 k p,z.1⟩,fun z => ⟨z.2,fun j q => (single g p q) ▸ z.1⟩⟩

theorem at_port (g : Cubic h i) {t} (bankMem : a ∈ bank h t) (p : Leg h i a k) : a ∈ ports h i t := by
  have out := (local_rest g).mp p.1
  have ht := (mem_filter.mp bankMem).2
  obtain ⟨_,_,hz,hw⟩ := BKWMixedPackPort.colors h i
  apply mem_filter.mpr
  refine ⟨bankMem,?_⟩
  rcases p.2.2 with r|r
  · have az : z h i ≠ a := by rintro rfl; simp [points] at out
    have l := shared_link G az (mem_filter.mp (mem_of_mem_erase r)).2 p.2.1
    have t0 : t = false := ht.symm.trans ((opposite_side h l).trans (by rw [hz]; rfl))
    rw [t0]; exact l
  have aw : w h i ≠ a := by rintro rfl; simp [points] at out
  have l := shared_link G aw (mem_filter.mp (mem_of_mem_erase r)).2 p.2.1
  have t1 : t = true := ht.symm.trans ((opposite_side h l).trans (by rw [hw]; rfl))
  rw [t1]; exact l

theorem away (g : Cubic h i) {t} (bankMem : a ∈ bank h t) (out : a ∉ ports h i t)
    (L : Item n m → List ℕ) (v : Table n m ℕ) (c : Fin m → ℕ) :
    after h i L v c a = avail h i L v (.inl a) := by
  ext x
  unfold after
  rw [mem_filter]
  exact ⟨And.left,fun p => ⟨p,fun _ q => (out (at_port g bankMem q)).elim⟩⟩

theorem two (h : Setting G b) (i : Idx G b) (s : Supply L) (v : Table n m ℕ) (a : Fin n) :
    2 ≤ (avail h i L v (.inl a)).card := by
  have := BKWMixedTenMiddle.low h i a
  have := (s.1 a).trans (free_card G L (inner h i) v (.inl a))
  unfold avail
  omega

theorem room (g : Cubic h i) (p : Leg h i a k) (s : Supply L) (v : Table n m ℕ) :
    3 ≤ (avail h i L v (.inl a)).card ∧ 2 ≤ (avail h i L v (.inr k)).card := by
  have := BKWMixedTenMiddle.leg g p
  have := BKWMixedTenMiddle.small p
  have := (s.1 a).trans (free_card G L (inner h i) v (.inl a))
  have := (s.2 k).trans (free_card G L (inner h i) v (.inr k))
  unfold avail
  omega

theorem shared (p : Cross h i k) (s : Supply L) (v : Table n m ℕ) :
    4 ≤ (avail h i L v (.inr k)).card := by
  have h := (s.2 k).trans (free_card G L (inner h i) v (.inr k))
  rw [BKWMixedTenMiddle.common p,card_empty,add_zero] at h
  exact h

end MathPapers.Combinatorics.BKWMixedTenFree
