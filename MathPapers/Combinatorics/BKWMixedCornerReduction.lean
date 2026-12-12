import MathPapers.Combinatorics.BKWMixedCornerShape

namespace MathPapers.Combinatorics.BKWMixedCornerReduction
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWCrownEdgeRows BKWNineRestriction BKWSectionSevenQuestions BKWThresholdStable
  BKWThresholdDense BKWThresholdObstruction BKWThresholdMinimal BKWMixedCornerTransfer
  BKWMixedCornerRoom BKWMixedCornerShape BKWMixedChainReduction

theorem reduce (G : Multi n m) (bad : Bad G 3) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H 3 ∧ Structure H 3 ∧ Avoid H 3 ∧
      IrreducibleCut H 3 ∧ Separated H := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    obtain ⟨k,l,kn,lm,H,h,f,av,d,cl⟩ := BKWMixedChainReduction.reduce G bad
    by_cases ok : Full H
    · exact ⟨k,l,kn,lm,H,h,f,av,d,separated H h.2.1.le cl ok⟩
    unfold Full at ok
    push_neg at ok
    obtain ⟨x,y,z,e,c,ne⟩ := ok
    let A := edges (zone H x y e)ᶜ
    have sz : size A + 3 = l := remaining H c
    have cap := (JMSBoundRows.select_bound H A).trans h.2.1.le
    have sub := bad_three (select H A) (BKWMixedChainTransfer.bip_select H h.1 A) cap
      (fun ok => h.2.2 (transfer H h.2.1.le c (by
        have b : BKWCrownMultiCounts.d H z ≤ 3 := (star_le H z).trans h.2.1.le
        omega) ok))
    obtain ⟨i,j,a,b,w,p⟩ := ih (size A) (by omega) _ sub
    exact ⟨i,j,a.trans kn,by omega,w,p⟩

theorem equivalent :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H ≤ 3 →
      mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H = 3 → Structure H 3 → Avoid H 3 →
      IrreducibleCut H 3 → Separated H → mixedChoosable H 5 4) := by
  constructor
  · intro h i j H bp eq _ _ _ _
    simpa [eq] using h H bp eq.le
  · intro h i j H bp cap
    by_cases low : maxDegree H ≤ 2
    · exact small H bp low le_rfl
    rw [show maxDegree H = 3 by omega]
    by_contra neg
    obtain ⟨_,_,_,_,K,b,s,a,d,c⟩ := reduce H (bad_three H bp cap neg)
    exact b.2.2 (h K b.1 b.2.1 s a d c)

end MathPapers.Combinatorics.BKWMixedCornerReduction

