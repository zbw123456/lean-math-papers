import MathPapers.Combinatorics.BKWThreeBank
import MathPapers.Combinatorics.BKWMixedPackSparse

namespace MathPapers.Combinatorics.BKWMixedPackResult
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWBalancedOrder BKWMixedPackShore BKWMixedPackLight
  BKWMixedPackSparse BKWThresholdStable BKWSectionSevenQuestions

def Numeric (G : Multi n m) (b : Fin n → Bool) :=
  4 ≤ (shoreSet b false).card ∧ 4 ≤ (shoreSet b true).card ∧
  4*(pairs G b).card ≤ n ∧ 6*n + 4*(pairs G b).card ≤ 5*m ∧
  ((pairs G b).card = 0 → 6 ≤ min (shoreSet b false).card (shoreSet b true).card)

theorem setting (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) : Setting G b :=
  ⟨side,bad.2.1.le,core.1.1.2.2.1,core.1.2.2.2,core.2⟩

theorem numeric (bad : Bad G 3) (core : Core G) (side : twoColor G univ b) : Numeric G b := by
  have h := setting bad core side
  have cut := core.1.2.2.1
  have simple_case (empty : (pairs G b).card = 0) :
      6 ≤ min (shoreSet b false).card (shoreSet b true).card := by
    by_contra! less
    have ok := BKWElevenCubicWidth.five G (no_double h empty) b side h.cap (by omega)
    rw [bad.2.1] at ok
    exact bad.2.2 ok
  have wide : 4 ≤ min (shoreSet b false).card (shoreSet b true).card := by
    by_contra! less
    have ok := BKWThreeBank.width_three G b side (by omega)
    rw [bad.2.1] at ok
    exact bad.2.2 ok
  exact ⟨(le_min_iff.mp wide).1,(le_min_iff.mp wide).2,order h,density h cut,simple_case⟩

theorem lower (h : Numeric G b) : 8 ≤ n ∧ 11 ≤ m := by
  obtain ⟨l,r,_,den,empty⟩ := h
  have sum := shore_sum b
  by_cases a : (pairs G b).card = 0
  · have := empty a; omega
  omega

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 8 ≤ k ∧ 11 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧ ∀ s, twoColor H univ s → Numeric H s := by
  obtain ⟨k,l,kn,lm,H,h,c⟩ := BKWMixedForkReduction.reduce G bad
  obtain ⟨s,a⟩ := h.1
  obtain ⟨p,q⟩ := lower (numeric h c a)
  exact ⟨k,l,kn,lm,p,q,H,h,c,fun _ => numeric h c⟩

theorem eleven_rows (h : Numeric G b) (few : m ≤ 11) :
    n = 8 ∧ m = 11 ∧ (pairs G b).card = 1 ∧
      (shoreSet b false).card = 4 ∧ (shoreSet b true).card = 4 := by
  obtain ⟨_,_⟩ := lower h
  obtain ⟨l,r,_,den,empty⟩ := h
  have sum := shore_sum b
  by_cases a : (pairs G b).card = 0
  · have := empty a; omega
  omega

theorem eleven_vertices (h : Numeric G b) (few : n ≤ 11) :
    1 ≤ (pairs G b).card ∧ (pairs G b).card ≤ 2 := by
  obtain ⟨_,_,_,_,empty⟩ := h
  have sum := shore_sum b
  by_cases a : (pairs G b).card = 0
  · have := empty a; omega
  omega

theorem ten_rows (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : m ≤ 10) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedPackResult
