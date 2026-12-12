import MathPapers.Combinatorics.BKWThresholdBatch

/-! No admissible omitted shore in a smallest mixed-list failure. -/
namespace MathPapers.Combinatorics.BKWThresholdMinimal
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreReduction
  BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions BKWNineRestriction
  BKWThresholdDrop BKWThresholdPeel BKWThresholdStable BKWThresholdObstruction BKWThresholdCut
variable {n m D : ℕ}

def Avoid (G : Multi n m) (D : ℕ) := ∀ S, Condition G D S → S = univ

theorem bad_after (G : Multi n m) (bad : Bad G D) {S} (cut : Condition G D S) :
    Bad (induced G S) D := by
  have bp : Bip (induced G S) := by
    obtain ⟨b,h⟩ := bad.1
    exact ⟨_,BKWCoreCircuits.induced_twoColor G S (b := b) fun x _ y _ => h x (mem_univ _) y (mem_univ _)⟩
  have no := mt (BKWThresholdBatch.transfer G bad.2.1.le cut) bad.2.2
  exact ⟨bp,le_antisymm ((max_induced G S).trans bad.2.1.le)
    (le_of_not_gt fun drop => no (slack _ bp drop)),no⟩

theorem residual (G : Multi n m) (bad : Bad G D) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H D ∧ Structure H D ∧ Avoid H D := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨k,l,kn,lm,H,h,f⟩ := obstruction G bad.1 bad.2.1 bad.2.2
    by_cases av : Avoid H D
    · exact ⟨k,l,kn,lm,H,h,f,av⟩
    unfold Avoid at av
    push_neg at av
    obtain ⟨S,cut,proper⟩ := av
    obtain ⟨i,j,hi,hj,W,w,u,v⟩ := ih (size S) (lt_of_lt_of_le (shrink proper) kn) _ (bad_after H h cut)
    exact ⟨i,j,hi.trans ((size_le _).trans kn),hj.trans ((size_le _).trans lm),W,w,u,v⟩

theorem iff_avoid : (∀ {i j : ℕ} (H : Multi i j), Bip H →
    mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j D : ℕ} (H : Multi i j), Bip H → maxDegree H = D → Structure H D → Avoid H D →
      mixedChoosable H (D+2) (D+1)) := by
  constructor
  · intro h i j D H bp hd _ _
    subst D
    exact h H bp
  · intro h i j G bp
    by_contra no
    obtain ⟨_,_,_,_,H,bad,f,av⟩ := residual G ⟨bp,rfl,no⟩
    exact bad.2.2 (h H bad.1 bad.2.1 f av)

end MathPapers.Combinatorics.BKWThresholdMinimal
