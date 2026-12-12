import MathPapers.Combinatorics.BKWMixedTenPalette

namespace MathPapers.Combinatorics.BKWMixedTenRepaint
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
open BKWMixedTenPalette BKWMixedThetaShared

variable {k j o : Fin m} {a d : ℕ}

theorem split (h : Setting G b) (i : Idx G b) (no : ¬ linked G (z h i) (w h i))
    {l} (p : l ∈ leftArm h i) (q : l ∈ rightArm h i) : False :=
  no (shared_link G (zw h i i) (mem_filter.mp (mem_of_mem_erase p)).2
    (mem_filter.mp (mem_of_mem_erase q)).2)

theorem gap (ok : Legal h i L v U V c) (no : ¬ linked G (z h i) (w h i))
    (p : k ∈ leftArm h i) (q : j ∈ leftArm h i) (kj : k ≠ j)
    (ha : a ∈ edge h i L v k) (hd : d ∈ edge h i L v j) (ad : a ≠ d)
    (s : Safe (pal L (.inl (x i))) (pal L (.inl (y i)) \ V) (pal L (.inr (e h i))) a d) :
    ∃ U' c', Legal h i L v U' V c' ∧ c' k = a ∧ c' j = d ∧ ∀ l ∈ rightArm h i, c' l = c l := by
  let c' (l) := if l = k then a else if l = j then d else c l
  have ca : c' k = a := by simp [c']
  have cd : c' j = d := by simp [c',kj.symm]
  have same (l) (hl : l ∈ rightArm h i) : c' l = c l := by
    have m : l ≠ k := fun e => split h i no (e.symm ▸ p) hl
    have n : l ≠ j := fun e => split h i no (e.symm ▸ q) hl
    simp [c',m,n]
  obtain ⟨U',sz,sub,wide⟩ := s
  obtain ⟨⟨_,sv,_,inc,_,_,⟨inj,good⟩⟩,rest⟩ := ok
  refine ⟨U',c',legal sz sv (plain sub) inc wide (pair
    (BKWMixedTenLeg.cover (left_size h i) p q kj) ha hd ad sub ca cd) ?_,ca,cd,same⟩
  constructor
  · intro l hl m hm eq
    rw [same _ hl,same _ hm] at eq
    exact inj hl hm eq
  intro l hl
  rw [same _ hl]
  exact ⟨rest l ((fixed_rows h i).mpr (.inr hl)),(good l hl).2⟩

theorem common (p : k ∈ leftArm h i) (q : j ∈ rightArm h i) (r : Cross h i o)
    (kj : k ≠ j) (ko : k ≠ o) (jo : j ≠ o)
    (ha : a ∈ edge h i L v k) (hd : d ∈ edge h i L v j)
    (s : Joint (pal L (.inl (x i))) (pal L (.inl (y i))) (pal L (.inr (e h i)))
      (pal L (.inr (f h i))) (edge h i L v o) a d) :
    ∃ U V c, Legal h i L v U V c ∧ c k = a ∧ c j = d := by
  obtain ⟨t,ht,ta,td,V,sv,hv,U,su,hu,wide⟩ := s
  let c (l) := if l = k then a else if l = j then d else t
  have ca : c k = a := by simp [c]
  have cd : c j = d := by simp [c,kj.symm]
  have ct : c o = t := by simp [c,ko.symm,jo.symm]
  exact ⟨U,V,c,legal su sv (plain hu) (plain hv) wide
    (pair (BKWMixedTenLeg.cover (left_size h i) p r.1 ko) ha ht ta.symm hu ca ct)
    (pair (BKWMixedTenLeg.cover (right_size h i) q r.2 jo) hd ht td.symm hv cd ct),ca,cd⟩

end MathPapers.Combinatorics.BKWMixedTenRepaint
