import MathPapers.Combinatorics.BKWMixedTenFinish

namespace MathPapers.Combinatorics.BKWMixedTenResult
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
open BKWMixedPackResult BKWMixedPackShore BKWMixedTightResult BKWMixedRestResult
  BKWThresholdStable BKWSectionSevenQuestions BKWBalancedOrder


theorem large (bad : Bad G 3) (core : Core G) : 12 ≤ n := by
  by_contra! p
  obtain ⟨s,a⟩ := bad.1
  have cfg := setting bad core a
  obtain ⟨eq,rows,num,reg⟩ := BKWMixedHoldResult.boundary bad core a (by omega)
  have := (bounds cfg true).2.2
  have := (bounds cfg false).2.2
  have := shore_sum s
  have width (v : Bool) : (shoreSet s v).card = 5 := by cases v <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pairs G s).card by omega)
  let j : Idx G s := ⟨u,hu⟩
  have g : Cubic cfg j := ⟨num,width,reg⟩
  exact bad.2.2 (BKWMixedTenFinish.solve g)

theorem boundary (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) (few : m ≤ 15) :
    n = 12 ∧ m = 15 ∧ (pairs G b).card = 0 ∧ BKWRectangleSubgraphs.simple G ∧
      (shoreSet b false).card = 6 ∧ (shoreSet b true).card = 6 ∧ (lows G).card = 6 := by
  have cfg := setting bad core side
  have := BKWMixedTenResult.large bad core
  obtain ⟨_,_,_,den,empty⟩ := numeric bad core side
  have no : (pairs G b).card = 0 := by omega
  obtain ⟨le1,le2⟩ := le_min_iff.mp (empty no)
  have := shore_sum b
  have := num_low cfg
  have rows := BKWMixedHoldResult.rows_lower bad core
  exact ⟨by omega,by omega,no,no_double cfg no,by omega,by omega,by omega⟩

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 12 ≤ k ∧ 15 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Strict H s ∧
        (l ≤ 15 → k = 12 ∧ l = 15 ∧ (pairs H s).card = 0 ∧ BKWRectangleSubgraphs.simple H ∧
          (shoreSet s false).card = 6 ∧ (shoreSet s true).card = 6 ∧ (lows H).card = 6) := by
  obtain ⟨k,l,kn,lm,_,lm',H,p,c,_⟩ := BKWMixedHoldResult.reduce G bad
  exact ⟨k,l,kn,lm,BKWMixedTenResult.large p c,lm',H,p,c,
    fun _ a => ⟨improved p c a,boundary p c a⟩⟩

theorem eleven_or_fourteen (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : n ≤ 11 ∨ m ≤ 14) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := BKWMixedTenResult.reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedTenResult
