import MathPapers.Combinatorics.BKWMixedFifteenPaint

namespace MathPapers.Combinatorics.BKWMixedFifteenResult
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
  BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
  BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse BKWBalancedOrder
variable {n m : ℕ} {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackResult BKWMixedPackShore BKWMixedTightResult BKWMixedRestResult
  BKWThresholdStable BKWSectionSevenQuestions BKWBalancedOrder


theorem density (bad : Bad G 3) (core : Core G) : 6*n + 6 ≤ 5*m := by
  obtain ⟨s,a⟩ := bad.1
  by_contra! less
  apply bad.2.2
  intro V E hv he
  exact BKWMixedFifteenPaint.solve (setting bad core a) core.1.2.2.1 less V E hv
    (fun e => (by decide : 3 ≤ 4).trans (he e))

theorem rows_lower (bad : Bad G 3) (core : Core G) : 16 ≤ m := by
  have := BKWMixedTenResult.large bad core
  have := BKWMixedFifteenResult.density bad core
  omega

theorem boundary (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) (few : m ≤ 16) :
    n = 12 ∧ m = 16 ∧ (pairs G b).card = 0 ∧ BKWRectangleSubgraphs.simple G ∧
      (shoreSet b false).card = 6 ∧ (shoreSet b true).card = 6 ∧ (lows G).card = 4 := by
  have cfg := setting bad core side
  have := BKWMixedTenResult.large bad core
  have := BKWMixedFifteenResult.density bad core
  have := BKWMixedFifteenResult.rows_lower bad core
  obtain ⟨r,t,_⟩ := improved bad core side
  obtain ⟨a,c⟩ := BKWMixedHoldResult.savings cfg bad
  have no : (pairs G b).card = 0 := by omega
  obtain ⟨le1,le2⟩ := le_min_iff.mp (r.2.2.2.2 no)
  have := shore_sum b
  have := num_low cfg
  exact ⟨by omega,by omega,no,no_double cfg no,by omega,by omega,by omega⟩

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 12 ≤ k ∧ 16 ≤ l ∧ 6*k+6 ≤ 5*l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Strict H s ∧
        (l ≤ 16 → k = 12 ∧ l = 16 ∧ (pairs H s).card = 0 ∧ BKWRectangleSubgraphs.simple H ∧
          (shoreSet s false).card = 6 ∧ (shoreSet s true).card = 6 ∧ (lows H).card = 4) := by
  obtain ⟨k,l,kn,lm,p,_,H,u,c,_⟩ := BKWMixedTenResult.reduce G bad
  exact ⟨k,l,kn,lm,p,BKWMixedFifteenResult.rows_lower u c,BKWMixedFifteenResult.density u c,H,u,c,
    fun _ a => ⟨improved u c a,boundary u c a⟩⟩

theorem eleven_or_fifteen (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : n ≤ 11 ∨ m ≤ 15) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := BKWMixedFifteenResult.reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedFifteenResult
