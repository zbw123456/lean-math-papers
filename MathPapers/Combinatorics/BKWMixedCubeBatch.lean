import MathPapers.Combinatorics.BKWMixedCubeRows

namespace MathPapers.Combinatorics.BKWMixedCubeBatch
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

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWSevenBatch BKWMixedChainRoom

noncomputable def arms (h : Setting G b) (i : Idx G b) : Active n m := base h \ tags (middle h i)

theorem low (g : Cubic h i) {a} (p : a ∈ rest h) :
    (neighbors G (arms h i) (.inl a)).card ≤ 1 := by
  have out := (local_rest g).mp p
  have az : a ≠ z h i := by rintro rfl; exact out (by simp [points])
  have aw : a ≠ w h i := by rintro rfl; exact out (by simp [points])
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨ta,tk⟩ := mem_filter.mp ht
  obtain ⟨ua,uk⟩ := mem_filter.mp hu
  obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ta).1
  obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp ua).1
  apply congrArg Sum.inr
  rcases (separate g).mp ta with q|q <;> rcases (separate g).mp ua with r|r
  · exact card_le_one.mp (thin g p az) k ((mem_bundle G).mpr ⟨tk,(mem_filter.mp (mem_of_mem_erase q)).2⟩)
      l ((mem_bundle G).mpr ⟨uk,(mem_filter.mp (mem_of_mem_erase r)).2⟩)
  · exact (BKWMixedCubeArm.split g q r tk uk).elim
  · exact (BKWMixedCubeArm.split g r q uk tk).elim
  · exact card_le_one.mp (thin g p aw) k ((mem_bundle G).mpr ⟨tk,(mem_filter.mp (mem_of_mem_erase q)).2⟩)
      l ((mem_bundle G).mpr ⟨uk,(mem_filter.mp (mem_of_mem_erase r)).2⟩)

theorem room (g : Cubic h i) (L : Item n m → List ℕ) (s : Supply L) :
    enough G L (base h) (middle h i) := by
  intro k hk
  let a := G.first.get k
  let c := G.second.get k
  have ha := in_rest g hk (show incident G a k from .inl rfl)
  have hc := in_rest g hk (show incident G c k from .inr rfl)
  have sub : neighbors G (arms h i) (.inr k) ⊆
      neighbors G (arms h i) (.inl a) ∪ neighbors G (arms h i) (.inl c) := by
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp p).1
    exact q.2.elim (fun x => mem_union_left _ (mem_filter.mpr ⟨p,x⟩))
      (fun x => mem_union_right _ (mem_filter.mpr ⟨p,x⟩))
  have b := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (low g ha) (low g hc)))
  exact (Nat.add_le_add (max_le (middle_degree g ha) (middle_degree g hc)) b).trans (s.2 k)

def paint (c : Fin m → ℕ) : Table n m ℕ :=
  table (Sum.elim (fun _ => none) (fun k => some (c k)))

theorem initial (g : Cubic h i) {L U V c} (ok : Protect h i L U V c) :
    valid G L (arms h i) (paint c) := by
  obtain ⟨_,_,_,_,_,⟨li,lm⟩,⟨ri,rm⟩⟩ := ok
  constructor
  · intro t ht
    obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ht).1
    refine ⟨c k,List.mem_toFinset.mp ?_,by simp [paint,lookup]⟩
    exact ((separate g).mp ht).elim (fun p => (lm _ p).1) (fun p => (rm _ p).1)
  · intro t ht u hu rel
    obtain ⟨k,rfl,_⟩ := old h (mem_sdiff.mp ht).1
    obtain ⟨l,rfl,_⟩ := old h (mem_sdiff.mp hu).1
    simp only [paint,lookup,Sum.elim_inr,Option.some.injEq]
    intro eq
    rcases (separate g).mp ht with p|p <;> rcases (separate g).mp hu with q|q
    · exact rel.1 (li p q (Option.some.inj eq))
    · exact rel.2.elim (BKWMixedCubeArm.split g p q (.inl rfl)) (BKWMixedCubeArm.split g p q (.inr rfl))
    · have r := flip_conflict G rel
      exact r.2.elim (BKWMixedCubeArm.split g q p (.inl rfl)) (BKWMixedCubeArm.split g q p (.inr rfl))
    · exact rel.1 (ri p q (Option.some.inj eq))

theorem complete (g : Cubic h i) (L : Item n m → List ℕ) (s : Supply L)
    {U V c} (ok : Protect h i L U V c) :
    ∃ t, valid G L (base h) t ∧ ∀ k, Sum.inr k ∈ arms h i → entry t (.inr k) = some (c k) := by
  let side := Vector.ofFn b
  refine ⟨batch G L (base h) (middle h i) side (paint c),
    batch_correct G L _ _ _ _ (initial g ok) ?_ (room g L s) (fun k =>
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

end MathPapers.Combinatorics.BKWMixedCubeBatch
