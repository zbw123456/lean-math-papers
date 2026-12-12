import MathPapers.Combinatorics.BKWMixedTenHoles

namespace MathPapers.Combinatorics.BKWMixedTenSize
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

theorem outer (g : Cubic h i) (t : Bool) :
    (nbr G univ (endpt h i (!t))).card = 3 ∧ linked G (endpt h i (!t)) (center i t) ∧
      center i t ≠ endpt h i t := by
  cases t
  · exact ⟨three g (h.sep _ _ _ _ (first h i)).2,swap G (center_link G (first h i)),disjoint_xw h i i⟩
  exact ⟨three g (h.sep _ _ _ _ (second h i)).2,swap G (center_link G (second h i)),disjoint_yz h i i⟩

theorem port_count (g : Cubic h i) (t : Bool) :
    (ports h i t).card = if linked G (endpt h i (!t)) (endpt h i t) then 1 else 2 := by
  let T := nbr G univ (endpt h i (!t))
  obtain ⟨sz,p,q⟩ := outer g t
  have eq : ports h i t = (T.erase (center i t)).erase (endpt h i t) := by
    ext a
    constructor
    · intro k
      obtain ⟨m,l⟩ := mem_filter.mp k
      have u := (mem_filter.mp m).1
      exact mem_erase.mpr ⟨by rintro rfl; exact (outside g t).2 u,mem_erase.mpr
        ⟨by rintro rfl; exact (outside g t).1 u,mem_filter.mpr ⟨mem_univ _,l⟩⟩⟩
    intro k
    obtain ⟨n,d⟩ := mem_erase.mp k
    obtain ⟨m,k⟩ := mem_erase.mp d
    have l := (mem_filter.mp k).2
    have r := opposite_side h l
    rw [(color h i (!t)).2,Bool.not_not] at r
    exact mem_filter.mpr ⟨((divide g r).resolve_left m).resolve_left n,l⟩
  have c : center i t ∈ T := mem_filter.mpr ⟨mem_univ _,p⟩
  have size : (T.erase (center i t)).card = 2 := by rw [card_erase_of_mem c]; exact congrArg (· - 1) sz
  rw [eq,card_erase_eq_ite,size]
  simp [T,nbr,q.symm]

theorem sizes (g : Cubic h i) :
    (ports h i false).card = (if linked G (z h i) (w h i) then 1 else 2) ∧
    (ports h i true).card = (if linked G (z h i) (w h i) then 1 else 2) := by
  have iff : linked G (w h i) (z h i) ↔ linked G (z h i) (w h i) := ⟨swap G,swap G⟩
  exact ⟨port_count g false,by simpa [endpt,iff] using port_count g true⟩

end MathPapers.Combinatorics.BKWMixedTenSize
