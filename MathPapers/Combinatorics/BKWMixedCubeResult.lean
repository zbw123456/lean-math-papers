import MathPapers.Combinatorics.BKWMixedCubeFinish

namespace MathPapers.Combinatorics.BKWMixedCubeResult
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

open BKWMixedPackResult BKWMixedPackShore BKWMixedTightResult BKWMixedRestResult
  BKWThresholdStable BKWSectionSevenQuestions BKWBalancedOrder

theorem large (bad : Bad G 3) (core : Core G) : 10 ≤ n := by
  by_contra! p
  obtain ⟨s,a⟩ := bad.1
  have cfg := setting bad core a
  obtain ⟨eq,_,num,reg⟩ := case_nine cfg bad core (by omega)
  obtain ⟨r,q,_⟩ := numeric bad core a
  have sum := shore_sum s
  have width (v : Bool) : (shoreSet s v).card = 4 := by cases v <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pairs G s).card by omega)
  let j : Idx G s := ⟨u,hu⟩
  have g : Cubic cfg j := ⟨num,width,reg⟩
  exact bad.2.2 (BKWMixedCubeFinish.solve g)

theorem rows_lower (bad : Bad G 3) (core : Core G) : 14 ≤ m := by
  have lo := BKWMixedCubeResult.large bad core
  obtain ⟨s,a⟩ := bad.1
  have cfg := setting bad core a
  obtain ⟨r,_,t⟩ := improved bad core a
  by_cases few : n ≤ 11
  · have := eleven_vertices r few
    by_cases one : (pairs G s).card ≤ 1
    · have := spare cfg bad one
      omega
    omega
  have := r.2.2.2.1
  omega

theorem boundary (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) (few : n ≤ 11) :
    (n = 10 ∧ m = 14 ∧ (pairs G b).card = 1) ∨
    (n = 10 ∧ m = 15 ∧ ((pairs G b).card = 1 ∨ (pairs G b).card = 2)) ∨
    (n = 11 ∧ m = 15 ∧ (pairs G b).card = 1) := by
  have cfg := setting bad core side
  obtain ⟨r,_,t⟩ := improved bad core side
  have := eleven_vertices r few
  have := (bounds cfg true).2.2
  have := (bounds cfg false).2.2
  have := shore_sum b
  have := rows_lower bad core
  have := BKWMixedCubeResult.large bad core
  by_cases one : (pairs G b).card ≤ 1
  · have := spare cfg bad one
    omega
  omega

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 10 ≤ k ∧ 14 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Strict H s := by
  obtain ⟨k,l,kn,lm,_,_,H,p,c,_⟩ := BKWMixedRestResult.reduce G bad
  exact ⟨k,l,kn,lm,BKWMixedCubeResult.large p c,rows_lower p c,H,p,c,fun _ => improved p c⟩

theorem nine_or_thirteen (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : n ≤ 9 ∨ m ≤ 13) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := BKWMixedCubeResult.reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedCubeResult
