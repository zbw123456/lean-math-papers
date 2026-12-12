import MathPapers.Combinatorics.BKWMixedTightFinish

namespace MathPapers.Combinatorics.BKWMixedTightResult
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightFinish BKWMixedPackResult BKWMixedPackShore BKWThresholdStable BKWBalancedOrder

def Strict (G : Multi n m) (b : Fin n → Bool) :=
  Numeric G b ∧ 4*(pairs G b).card + 2 ≤ n ∧ n + 2*(pairs G b).card + 1 ≤ m

theorem extra (h : Setting G b) (bad : Bad G 3) :
    ∃ a, d G a = 3 ∧ a ∉ cover h := by
  by_contra no
  push_neg at no
  exact bad.2.2 (solve h no)

theorem improved (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) :
    Strict G b := by
  have h := setting bad core side
  obtain ⟨a,da,out⟩ := extra h bad
  have dis : Disjoint (lows G) (insert a (cover h)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have low := (mem_filter.mp hi).2
    rcases mem_insert.mp hj with rfl|p
    · omega
    · have := degree_three h p
      omega
  have count := card_le_univ (lows G ∪ insert a (cover h))
  rw [card_union_of_disjoint dis,card_insert_of_not_mem out,cover_size,Fintype.card_fin] at count
  have low := num_low h
  obtain ⟨_,l₁,l₂⟩ := bounds h false
  obtain ⟨_,r₁,r₂⟩ := bounds h true
  have sum := shore_sum b
  refine ⟨numeric bad core side,?_,?_⟩ <;> omega

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 8 ≤ k ∧ 11 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Strict H s := by
  obtain ⟨k,l,kn,lm,p,q,H,h,c,_⟩ := BKWMixedPackResult.reduce G bad
  exact ⟨k,l,kn,lm,p,q,H,h,c,fun _ => improved h c⟩

theorem nine (r : Strict G b) (h : Setting G b) (few : n ≤ 9) :
    (pairs G b).card = 1 ∧ 11 ≤ m ∧ (n = 9 → m = 12) := by
  obtain ⟨p,q⟩ := lower r.1
  obtain ⟨one,_⟩ := eleven_vertices r.1 (by omega)
  obtain ⟨a,c,d⟩ := r
  have sum := shore_sum b
  have := (bounds h false).2.2
  have := (bounds h true).2.2
  omega

end MathPapers.Combinatorics.BKWMixedTightResult
