import MathPapers.Combinatorics.BKWMixedForkTransfer

namespace MathPapers.Combinatorics.BKWMixedForkReduction
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWCrownEdgeRows BKWNineRestriction BKWSectionSevenQuestions BKWThresholdStable
  BKWThresholdDense BKWThresholdObstruction BKWThresholdMinimal BKWMixedForkTransfer
  BKWMixedCornerShape BKWMixedChainReduction BKWMixedForkShape

def UniqueNeighbor (G : Multi n m) := ∀ x y u v z e f, ¬ Fork G x y u v z e f

def Base (G : Multi n m) := Structure G 3 ∧ Avoid G 3 ∧ IrreducibleCut G 3 ∧ Separated G

def Core (G : Multi n m) := Base G ∧ UniqueNeighbor G

abbrev Property := ∀ {i j : ℕ}, Multi i j → Prop

def Reduces (P : Property) :=
  ∀ {n m : ℕ} (G : Multi n m), Bad G 3 →
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H 3 ∧ P H

theorem refine_core (P Q : Property) (start : Reduces P)
    (step : ∀ {k l} (H : Multi k l), Bad H 3 → P H → ¬ Q H →
      ∃ A : Nodes l, size A < l ∧ (mixedChoosable (select H A) 5 4 → mixedChoosable H 5 4)) :
    Reduces (fun H => P H ∧ Q H) := by
  intro n m G bad
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    obtain ⟨k,l,kn,lm,H,h,p⟩ := start G bad
    by_cases ok : Q H
    · exact ⟨k,l,kn,lm,H,h,p,ok⟩
    obtain ⟨A,sz,lift⟩ := step H h p ok
    have cap := (JMSBoundRows.select_bound H A).trans h.2.1.le
    have sub := bad_three (select H A) (BKWMixedChainTransfer.bip_select H h.1 A) cap
      (fun z => h.2.2 (lift z))
    obtain ⟨i,j,a,b,w,r⟩ := ih (size A) (by omega) _ sub
    exact ⟨i,j,a.trans kn,by omega,w,r⟩

theorem sufficient (P : Property) (red : Reduces P) :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H ≤ 3 →
      mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H = 3 → P H → mixedChoosable H 5 4) := by
  constructor
  · intro h i j H bp eq _
    simpa [eq] using h H bp eq.le
  · intro h i j H bp cap
    by_cases low : maxDegree H ≤ 2
    · exact small H bp low le_rfl
    rw [show maxDegree H = 3 by omega]
    by_contra neg
    obtain ⟨_,_,_,_,K,b,p⟩ := red H (bad_three H bp cap neg)
    exact b.2.2 (h K b.1 b.2.1 p)

theorem reduce : Reduces Core := by
  apply refine_core Base UniqueNeighbor (fun H => BKWMixedCornerReduction.reduce H)
  intro k l H h _ no
  unfold UniqueNeighbor at no
  push_neg at no
  obtain ⟨x,y,u,v,z,e,f,c⟩ := no
  have sz := remaining H h.2.1.le h.1 c
  exact ⟨edges (block H x y u v z e f)ᶜ,by omega,transfer H h.2.1.le h.1 c⟩

theorem equivalent :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H ≤ 3 →
      mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H = 3 → Core H → mixedChoosable H 5 4) :=
  sufficient Core reduce

end MathPapers.Combinatorics.BKWMixedForkReduction
