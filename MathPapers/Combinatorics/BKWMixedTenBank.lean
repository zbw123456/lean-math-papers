import MathPapers.Combinatorics.BKWMixedTenShape

namespace MathPapers.Combinatorics.BKWMixedTenBank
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

noncomputable def bank (h : Setting G b) (t : Bool) :=
  (rest h).filter (fun a => b a = t)

noncomputable def endpt (h : Setting G b) (i : Idx G b) (t : Bool) :=
  if t then z h i else w h i

def center (i : Idx G b) (t : Bool) := if t then y i else x i

theorem color (h : Setting G b) (i : Idx G b) (t : Bool) :
    b (center i t) = t ∧ b (endpt h i t) = t := by
  obtain ⟨p,q,r,s⟩ := colors h i
  cases t <;> simp [center,endpt,p,q,r,s]

theorem outside (g : Cubic h i) (t : Bool) :
    center i t ∉ rest h ∧ endpt h i t ∉ rest h := by
  cases t <;> simp [local_rest g,center,endpt,points]

theorem opposite_side (h : Setting G b) {a c} (l : linked G a c) :
    b c = !(b a) := by
  have t := h.side _ (mem_univ _) _ (mem_univ _) l
  cases p : b a <;> cases q : b c <;> simp [p,q] at t ⊢

theorem divide (g : Cubic h i) {a t} (k : b a = t) :
    a = center i t ∨ a = endpt h i t ∨ a ∈ bank h t := by
  obtain ⟨p,q,r,s⟩ := colors h i
  by_cases z : a ∈ rest h
  · exact .inr (.inr (mem_filter.mpr ⟨z,k⟩))
  have inGroup := not_not.mp (mt (local_rest g).mpr z)
  simp only [points,mem_insert,mem_singleton] at inGroup
  subst t
  rcases inGroup with rfl|rfl|rfl|rfl <;> simp [p,q,r,s,center,endpt]

theorem avoid (g : Cubic h i) {a} (p : a ∈ rest h) (t : Bool) :
    ¬ linked G a (center i t) := by
  intro l
  have out := (local_rest g).mp p
  cases t
  · rcases saturated G h.cap (first h i) (swap G l) with rfl|rfl <;> simp [points] at out
  rcases saturated G h.cap (second h i) (swap G l) with rfl|rfl <;> simp [points] at out

noncomputable def ports (h : Setting G b) (i : Idx G b) (t : Bool) :=
  (bank h t).filter (linked G (endpt h i (!t)))

theorem sub (g : Cubic h i) {a t} (p : a ∈ bank h t) :
    nbr G univ a ⊆ insert (endpt h i (!t)) (bank h (!t)) := by
  intro c hc
  have l := (mem_filter.mp hc).2
  have p' := mem_filter.mp p
  have opp := (opposite_side h l).trans (congrArg Bool.not p'.2)
  exact mem_insert.mpr ((divide g opp).resolve_left (fun k => avoid g p'.1 _ (k ▸ l)))

end MathPapers.Combinatorics.BKWMixedTenBank
