import MathPapers.Combinatorics.BKWMixedTenFree

namespace MathPapers.Combinatorics.BKWMixedTenPalette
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
open BKWMixedTenFree BKWMixedThetaGuard

noncomputable def edge (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ)
    (v : Table n m ℕ) (k) := avail h i L v (.inr k)

def pal (L : Item n m → List ℕ) (x) := (L x).toFinset

theorem lift {A : Nodes m} (p : Pick (edge h i L v) A U c) :
    Pick (fun k => pal L (.inr k)) A U c := by
  refine ⟨p.1,fun k hk => ⟨?_,(p.2 _ hk).2⟩⟩
  have t := (p.2 k hk).1
  unfold edge avail at t
  rw [free_set] at t
  exact (mem_sdiff.mp t).1

theorem legal (u : U.card = 2) (z : V.card = 2) (su : U ⊆ pal L (.inr (e h i)))
    (sv : V ⊆ pal L (.inr (f h i)))
    (wide : 4 ≤ ((pal L (.inl (x i)) \ U) ∪ (pal L (.inl (y i)) \ V)).card)
    (l : Pick (edge h i L v) (leftArm h i) U c) (r : Pick (edge h i L v) (rightArm h i) V c) :
    Legal h i L v U V c := by
  refine ⟨⟨u,z,su,sv,wide,lift l,lift r⟩,?_⟩
  intro k hk
  rcases (fixed_rows h i).mp hk with a|a
  · exact (l.2 k a).1
  exact (r.2 k a).1

variable {A : Nodes m} {k j : Fin m} {E : Finset ℕ} {a d : ℕ}

theorem pair {B : Fin m → Finset ℕ} (eq : A = {k,j}) (ha : a ∈ B k) (hd : d ∈ B j)
    (ad : a ≠ d) (sub : U ⊆ (E.erase a).erase d) (ca : c k = a) (cd : c j = d) :
    Pick B A U c := by
  rw [eq]
  constructor
  · intro l hl m hm h
    simp only [mem_coe,mem_insert,mem_singleton] at hl hm
    rcases hl with rfl|rfl <;> rcases hm with rfl|rfl <;> first | rfl | simp [ca,cd,ad,ad.symm] at h
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · rw [ca]
    exact ⟨ha,fun q => (mem_erase.mp (mem_of_mem_erase (sub q))).1 rfl⟩
  rw [cd]
  exact ⟨hd,fun q => (mem_erase.mp (sub q)).1 rfl⟩

theorem plain (p : U ⊆ (E.erase a).erase d) : U ⊆ E :=
  fun _ q => mem_of_mem_erase (mem_of_mem_erase (p q))

theorem safe (p : Legal h i L v U V c) (m1 : k ∈ leftArm h i) (m2 : j ∈ leftArm h i) :
    Safe (pal L (.inl (x i))) (pal L (.inl (y i)) \ V) (pal L (.inr (e h i))) (c k) (c j) := by
  obtain ⟨⟨sz,_,su,_,wide,⟨_,l⟩,_⟩,_⟩ := p
  refine ⟨U,sz,?_,wide⟩
  intro a ha
  exact mem_erase.mpr ⟨by rintro rfl; exact (l _ m2).2 ha,
    mem_erase.mpr ⟨by rintro rfl; exact (l _ m1).2 ha,su ha⟩⟩

end MathPapers.Combinatorics.BKWMixedTenPalette
