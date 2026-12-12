import MathPapers.Combinatorics.BKWMixedTenTriple

namespace MathPapers.Combinatorics.BKWMixedTenAssign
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

open BKWMixedTenBank BKWMixedTenTriple

def Correct (h : Setting G b) (P : Fin n → Finset ℕ) :=
  ∃ C : Fin n → ℕ, (∀ a ∈ rest h, C a ∈ P a) ∧
    ∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c

theorem assign {S : Nodes n} {p q r} (t : Row S p q r) (u v w : ℕ) :
    ∃ C : Fin n → ℕ, C p = u ∧ C q = v ∧ C r = w :=
  ⟨fun a => if a = p then u else if a = q then v else w,
    by simp,by simp [t.pq.symm],by simp [t.pr.symm,t.qr.symm]⟩

theorem combine (h : Setting G b) (P : Fin n → Finset ℕ) (L R : Fin n → ℕ)
    (l : ∀ a ∈ bank h false, L a ∈ P a) (r : ∀ a ∈ bank h true, R a ∈ P a)
    (ok : ∀ a ∈ bank h false, ∀ c ∈ bank h true, linked G a c → L a ≠ R c) : Correct h P := by
  refine ⟨fun a => if b a then R a else L a,?_,?_⟩
  · intro a ha
    cases t : b a
    · simpa [t] using l a (mem_filter.mpr ⟨ha,t⟩)
    simpa [t] using r a (mem_filter.mpr ⟨ha,t⟩)
  intro a ha c hc e
  have t := opposite_side h e
  cases s : b a
  · rw [s] at t
    simpa [s,t] using ok a (mem_filter.mpr ⟨ha,s⟩) c (mem_filter.mpr ⟨hc,t⟩) e
  rw [s] at t
  simpa [s,t] using (ok c (mem_filter.mpr ⟨hc,t⟩) a (mem_filter.mpr ⟨ha,s⟩) (swap G e)).symm

variable {p q r u v w : Fin n} {P : Fin n → Finset ℕ}

theorem colors (left : Row (bank h false) p q r) (right : Row (bank h true) u v w)
    (pu : ¬ linked G p u) {a b' c d e f : ℕ}
    (l : a ∈ P p) (m : b' ∈ P q) (n : c ∈ P r) (o : d ∈ P u) (j : e ∈ P v) (k : f ∈ P w)
    (pv : a ≠ e) (pw : a ≠ f) (qu : b' ≠ d) (qv : linked G q v → b' ≠ e)
    (qw : b' ≠ f) (ru : c ≠ d) (rv : c ≠ e) (rw : c ≠ f) : Correct h P := by
  obtain ⟨L,la,lb,lc⟩ := assign left a b' c
  obtain ⟨R,rd,re,rf⟩ := assign right d e f
  apply combine h P L R
  · intro t ht
    rw [left.eq] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [la,lb,lc,l,m,n]
  · intro t ht
    rw [right.eq] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [rd,re,rf,o,j,k]
  intro t ht s hs
  rw [left.eq] at ht
  rw [right.eq] at hs
  simp only [mem_insert,mem_singleton] at ht hs
  rcases ht with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl <;>
    simp [la,lb,lc,rd,re,rf,pu,pv,pw,qu,qv,qw,ru,rv,rw]
  exact qv

end MathPapers.Combinatorics.BKWMixedTenAssign
