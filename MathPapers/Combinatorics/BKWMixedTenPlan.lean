import MathPapers.Combinatorics.BKWMixedTenMiddle

namespace MathPapers.Combinatorics.BKWMixedTenPlan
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

def Legal (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (v : Table n m ℕ)
    (U V : Finset ℕ) (c : Fin m → ℕ) :=
  Protect h i L U V c ∧ ∀ k, Sum.inr k ∈ arms h i → c k ∈ avail h i L v (.inr k)

def Works (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (v : Table n m ℕ) (c : Fin m → ℕ) :=
  ∃ P : Fin n → Finset ℕ, Correct h P ∧ ∀ a ∈ rest h, ∀ t ∈ P a, t ∈ avail h i L v (.inl a) ∧
    ∀ k, Leg h i a k → t ≠ c k

def Plan (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (v : Table n m ℕ) :=
  ∃ U V c, Legal h i L v U V c ∧ Works h i L v c

theorem initial (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (s : Supply L) :
    ∃ v, valid G L (base h) v ∧ ∃ U V c, Legal h i L v U V c := by
  obtain ⟨U,V,c,p⟩ := BKWMixedHoldReserve.protect h i L s
  obtain ⟨v,q,r⟩ := BKWMixedHoldBatch.complete h i L s p
  refine ⟨v,q,U,V,c,p,?_⟩
  intro k hk
  have a := (mem_sdiff.mp hk).1
  obtain ⟨t,ht,eq⟩ := q.1 _ a
  rw [r k hk] at eq
  have same := Option.some.inj eq
  subst t
  unfold avail
  rw [free_set]
  refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr ht,?_⟩
  intro j
  obtain ⟨u,hu,mem⟩ := mem_biUnion.mp j
  obtain ⟨m,l⟩ := mem_filter.mp hu
  have ok := q.2 _ a _ (mem_sdiff.mp m).1 l
  rw [r k hk] at ok
  exact ok (by symm; simpa using mem)

theorem change (vok : valid G L (base h) v) (p : Legal h i L v U V c) :
    ∃ t, valid G L (base h) t ∧ (∀ k, Sum.inr k ∈ arms h i → entry t (.inr k) = some (c k)) ∧
      ∀ a ∈ inner h i, entry t a = entry v a := by
  let t := table fun x => if x ∈ arms h i then entry (paint c) x else entry v x
  have arm (a) (ha : a ∈ arms h i) : entry t a = entry (paint c) a := by simp [t,lookup,ha]
  have keep (a) (ha : a ∉ arms h i) : entry t a = entry v a := by simp [t,lookup,ha]
  have same (k) (hk : Sum.inr k ∈ arms h i) : entry t (.inr k) = some (c k) := by
    rw [arm _ hk]; simp [paint,lookup]
  have old := BKWMixedHoldBatch.initial h i p.1
  have sep (a) (ha : a ∈ arms h i) (j) (hj : j ∈ base h) (out : j ∉ arms h i)
      (rel : conflict G a j) : entry t a ≠ entry t j := by
    obtain ⟨k,rfl,_⟩ := BKWMixedTightRoom.old h (mem_sdiff.mp ha).1
    have mem := p.2 k ha
    unfold avail at mem
    rw [free_set] at mem
    rw [same _ ha,keep _ out]
    intro eq
    exact (mem_sdiff.mp mem).2 (mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,out⟩,rel⟩,by simp [←eq]⟩)
  refine ⟨t,⟨?_,?_⟩,same,fun a p => keep a (mem_sdiff.mp p).2⟩
  · intro a ha
    by_cases q : a ∈ arms h i
    · rw [arm _ q]; exact old.1 a q
    rw [keep _ q]; exact vok.1 a ha
  intro a ha j hj rel
  by_cases q : a ∈ arms h i
  · by_cases r : j ∈ arms h i
    · rw [arm _ q,arm _ r]; exact old.2 a q j r rel
    exact sep a q j hj r rel
  by_cases r : j ∈ arms h i
  · exact (sep j r a ha q (flip_conflict G rel)).symm
  rw [keep _ q,keep _ r]
  exact vok.2 a ha j hj rel

end MathPapers.Combinatorics.BKWMixedTenPlan
