import MathPapers.Combinatorics.BKWMixedHoldCount

namespace MathPapers.Combinatorics.BKWMixedHoldBatch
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

open BKWMixedHoldArm BKWSevenBatch BKWMixedChainRoom

theorem cross_ok (h : Setting G b) (i : Idx G b) {k l} (p : k ∈ leftArm h i)
    (q : l ∈ rightArm h i) {c : Fin m → ℕ} (li : Set.InjOn c (leftArm h i))
    (ri : Set.InjOn c (rightArm h i)) (rel : conflict G (.inr k) (.inr l)) (eq : c k = c l) : False := by
  have act {a} (r : incident G a k) (s : incident G a l) : False := by
    rcases crossing h i p q r s with rfl|rfl
    · have no := (active h i (out_right h i q)).1
      have m : l ∈ leftArm h i :=
        mem_erase.mpr ⟨by rintro rfl; exact no (first h i).2.2.2.2.1,mem_filter.mpr ⟨mem_univ _,s⟩⟩
      exact rel.1 (li p m eq)
    · have no := (active h i (out_left h i p)).2
      have m : k ∈ rightArm h i :=
        mem_erase.mpr ⟨by rintro rfl; exact no (second h i).2.2.2.2.1,mem_filter.mpr ⟨mem_univ _,r⟩⟩
      exact rel.1 (ri m q eq)
  exact rel.2.elim (act (.inl rfl)) (act (.inr rfl))

theorem initial (h : Setting G b) (i : Idx G b) {L U V c} (ok : Protect h i L U V c) :
    valid G L (arms h i) (paint c) := by
  obtain ⟨_,_,_,_,_,⟨li,lm⟩,⟨ri,rm⟩⟩ := ok
  constructor
  · intro t ht
    obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ht).1
    refine ⟨c k,List.mem_toFinset.mp ?_,by simp [paint,lookup]⟩
    exact ((fixed_rows h i).mp ht).elim (fun p => (lm _ p).1) (fun p => (rm _ p).1)
  · intro t ht u hu rel
    obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ht).1
    obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp hu).1
    simp only [paint,lookup,Sum.elim_inr,Option.some.injEq]
    intro eq
    rcases (fixed_rows h i).mp ht with p|p <;> rcases (fixed_rows h i).mp hu with q|q
    · exact rel.1 (li p q (Option.some.inj eq))
    · exact cross_ok h i p q li ri rel (Option.some.inj eq)
    · exact cross_ok h i q p li ri (flip_conflict G rel) (Option.some.inj eq).symm
    · exact rel.1 (ri p q (Option.some.inj eq))

theorem complete (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ) (s : Supply L)
    {U V c} (ok : Protect h i L U V c) :
    ∃ t, valid G L (base h) t ∧ ∀ k, Sum.inr k ∈ arms h i → entry t (.inr k) = some (c k) := by
  let side := Vector.ofFn b
  refine ⟨batch G L (base h) (middle h i) side (paint c),
    batch_correct G L _ _ _ _ (BKWMixedHoldBatch.initial h i ok) ?_ (BKWMixedHoldCount.room h i L s) (fun k =>
      lt_of_lt_of_le (by decide : 0 < 4) (s.2 k)),?_⟩
  · intro k _
    simpa [side,Vector.get] using h.side (G.first.get k) (mem_univ _) (G.second.get k)
      (mem_univ _) ⟨k,Or.inl ⟨rfl,rfl⟩⟩
  · intro k hk
    have no : k ∉ middle h i := fun p => (mem_sdiff.mp hk).2 ((mem_tags ..).mpr p)
    unfold batch
    split
    · simp [paint,lookup]
    · simp [entry,Vector.get,no,paint,table]

end MathPapers.Combinatorics.BKWMixedHoldBatch
