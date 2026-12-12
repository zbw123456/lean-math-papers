import MathPapers.Combinatorics.BKWMixedRestFinish

namespace MathPapers.Combinatorics.BKWMixedRestResult
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestSet BKWThresholdStable BKWSectionSevenQuestions BKWMixedTightResult
  BKWMixedPackResult BKWMixedPackShore

theorem spare (h : Setting G b) (bad : Bad G 3) (fewPairs : (pairs G b).card ≤ 1) :
    n + 2*(pairs G b).card + 2 ≤ m := by
  have large : 3 ≤ (rest h).card := by
    by_contra! p
    exact bad.2.2 (BKWMixedRestFinish.solve h (few h fewPairs (by omega)))
  have := BKWMixedRestSet.count h
  omega

theorem lower_rows (bad : Bad G 3) (core : Core G) : 12 ≤ m := by
  obtain ⟨s,a⟩ := bad.1
  have h := setting bad core a
  by_contra! low
  obtain ⟨p,q,r,_⟩ := eleven_rows (numeric bad core a) (by omega)
  have := spare h bad r.le
  omega

theorem case_nine (h : Setting G b) (bad : Bad G 3) (core : Core G) (small : n ≤ 9) :
    n = 8 ∧ m = 12 ∧ (pairs G b).card = 1 ∧ ∀ a, d G a = 3 := by
  have t := improved bad core h.side
  obtain ⟨num,_,nine⟩ := BKWMixedTightResult.nine t h small
  have hi := spare h bad num.le
  have low := (lower t.1).1
  have cnt := num_low h
  have eq : n = 8 := by omega
  have rows : m = 12 := by omega
  refine ⟨eq,rows,num,?_⟩
  intro a
  have min := minimum h a
  have p : d G a ≤ 3 := (star_le G a).trans h.cap
  by_contra neg
  have mem : a ∈ lows G := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := card_pos.mpr (show (lows G).Nonempty from ⟨a,mem⟩)
  omega

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ 8 ≤ k ∧ 12 ≤ l ∧
      ∃ H : Multi k l, Bad H 3 ∧ Core H ∧
      ∀ s, twoColor H univ s → Strict H s ∧
        ((pairs H s).card ≤ 1 → k + 2*(pairs H s).card + 2 ≤ l) ∧
        (k ≤ 9 → k = 8 ∧ l = 12 ∧ (pairs H s).card = 1 ∧ ∀ a, d H a = 3) := by
  obtain ⟨k,l,kn,lm,p,_,H,h,c,_⟩ := BKWMixedTightResult.reduce G bad
  exact ⟨k,l,kn,lm,p,lower_rows h c,H,h,c,fun _ side =>
    ⟨improved h c side,spare (setting h c side) h,case_nine (setting h c side) h c⟩⟩

theorem at_most_eleven (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (tiny : m ≤ 11) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases low : maxDegree G ≤ 2
  · exact small G bp low le_rfl
  have eq : maxDegree G = 3 := by omega
  rw [eq]
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_⟩ := BKWMixedRestResult.reduce G ⟨bp,eq,bad⟩
  omega

end MathPapers.Combinatorics.BKWMixedRestResult
