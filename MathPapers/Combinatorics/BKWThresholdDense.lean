import MathPapers.Combinatorics.BKWThresholdHigh
import MathPapers.Combinatorics.BKWThresholdMinimal

/-! Any failure admits a high-degree obstruction at every threshold. -/
namespace MathPapers.Combinatorics.BKWThresholdDense
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreReduction
  BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions BKWNineRestriction
  BKWThresholdDrop BKWThresholdStable BKWThresholdObstruction BKWThresholdMinimal
  BKWThresholdHigh BKWThresholdCross
variable {n m k D : ℕ}

def IrreducibleCut (G : Multi n m) (D : ℕ) := ∀ S, Admissible G D S → S = univ

theorem bad_after (G : Multi n m) (bad : Bad G D) {S} (cut : Admissible G D S) :
    Bad (induced G S) D := by
  have bp : Bip (induced G S) := by
    obtain ⟨b,h⟩ := bad.1
    exact ⟨_,BKWCoreCircuits.induced_twoColor G S (b := b) fun x _ y _ => h x (mem_univ _) y (mem_univ _)⟩
  have no := mt (BKWThresholdInternal.transfer G bad.2.1.le cut) bad.2.2
  exact ⟨bp,le_antisymm ((max_induced G S).trans bad.2.1.le)
    (le_of_not_gt fun drop => no (slack _ bp drop)),no⟩

theorem residual (G : Multi n m) (bad : Bad G D) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H D ∧ Structure H D ∧ Avoid H D ∧ IrreducibleCut H D := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨k,l,kn,lm,H,h,f,av⟩ := BKWThresholdMinimal.residual G bad
    by_cases stop : IrreducibleCut H D
    · exact ⟨k,l,kn,lm,H,h,f,av,stop⟩
    unfold IrreducibleCut at stop
    push_neg at stop
    obtain ⟨S,cut,proper⟩ := stop
    obtain ⟨i,j,hi,hj,W,w,u,v,t⟩ := ih (size S) (lt_of_lt_of_le (shrink proper) kn) _ (bad_after H h cut)
    exact ⟨i,j,hi.trans ((size_le _).trans kn),hj.trans ((size_le _).trans lm),W,w,u,v,t⟩

theorem dense (G : Multi n m) (bad : Bad G D) (pos : 1 ≤ k) (half : 2*k ≤ D+1) :
    D < maxDegree (induced G (highSet G k)) + k := by
  have no := bad.2.2
  rw [←bad.2.1] at half no ⊢
  exact lt_of_not_ge fun h => no (bipartite G bad.1 pos half h)

theorem iff_dense : (∀ {i j : ℕ} (H : Multi i j), Bip H →
    mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j D : ℕ} (H : Multi i j), Bip H → maxDegree H = D → Structure H D → Avoid H D →
      IrreducibleCut H D → (∀ k, 1 ≤ k → 2*k ≤ D+1 → D < maxDegree (induced H (highSet H k)) + k) →
      mixedChoosable H (D+2) (D+1)) := by
  constructor
  · intro h i j D H bp hd _ _ _ _
    subst D
    exact h H bp
  · intro h i j G bp
    by_contra no
    obtain ⟨_,_,_,_,H,bad,f,av,stop⟩ := residual G ⟨bp,rfl,no⟩
    exact bad.2.2 (h H bad.1 bad.2.1 f av stop (fun _ => dense H bad))

end MathPapers.Combinatorics.BKWThresholdDense
