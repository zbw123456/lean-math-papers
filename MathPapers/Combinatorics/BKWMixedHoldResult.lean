import MathPapers.Combinatorics.BKWMixedHoldTwo

namespace MathPapers.Combinatorics.BKWMixedHoldResult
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
open BKWMixedPackResult BKWMixedPackShore BKWMixedTightResult BKWMixedRestResult
  BKWThresholdStable BKWSectionSevenQuestions BKWBalancedOrder


theorem savings (h : Setting G b) (bad : Bad G 3) :
    ((pairs G b).card = 1 → n+5 ≤ m) ∧ ((pairs G b).card = 2 → n+6 ≤ m) := by
  have cnt := BKWMixedRestSet.count h
  constructor
  · intro p
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pairs G b).card by omega)
    by_contra! less
    exact bad.2.2 (BKWMixedHoldFinish.solve h ⟨u,hu⟩ (BKWMixedHoldFour.one h _ p (by omega)))
  · intro p
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pairs G b).card by omega)
    by_contra! less
    exact bad.2.2 (BKWMixedHoldFinish.solve h ⟨u,hu⟩ (BKWMixedHoldTwo.two h _ p (by omega)))

theorem boundary (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) (few : n ≤ 11) :
    n = 10 ∧ m = 15 ∧ (pairs G b).card = 1 ∧ ∀ a, d G a = 3 := by
  have h := setting bad core side
  have q := BKWMixedCubeResult.boundary bad core side few
  obtain ⟨a,c⟩ := savings h bad
  have cnt := num_low h
  have eq : n = 10 ∧ m = 15 ∧ (pairs G b).card = 1 := by omega
  refine ⟨eq.1,eq.2.1,eq.2.2,?_⟩
  intro a
  have min := minimum h a
  have p : d G a ≤ 3 := (star_le G a).trans h.cap
  by_contra neg
  have mem : a ∈ lows G := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := card_pos.mpr (show (lows G).Nonempty from ⟨a,mem⟩)
  omega


theorem rows_lower (bad : Bad G 3) (core : Core G) : 15 ≤ m := by
  obtain ⟨s,a⟩ := bad.1
  by_cases few : n ≤ 11
  · exact (boundary bad core a few).2.1.ge
  have := (numeric bad core a).2.2.2.1
  omega

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 10 ≤ k ∧ 15 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Strict H s ∧
        (k ≤ 11 → k = 10 ∧ l = 15 ∧ (pairs H s).card = 1 ∧ ∀ a, d H a = 3) := by
  obtain ⟨k,l,kn,lm,_,_,H,p,c,_⟩ := BKWMixedRestResult.reduce G bad
  exact ⟨k,l,kn,lm,BKWMixedCubeResult.large p c,rows_lower p c,H,p,c,fun _ a => ⟨improved p c a,boundary p c a⟩⟩

theorem nine_or_fourteen (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : n ≤ 9 ∨ m ≤ 14) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := BKWMixedHoldResult.reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedHoldResult
