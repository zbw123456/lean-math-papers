import MathPapers.Combinatorics.BKWThresholdHeavy

/-! Simultaneous structural restrictions on a counterexample of unchanged maximum degree. -/
namespace MathPapers.Combinatorics.BKWThresholdObstruction
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenState
  BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions BKWThresholdDrop
  BKWThresholdPeel BKWThresholdStable BKWThresholdSupport BKWForestBundles
variable {n m D : ℕ}

def Structure (G : Multi n m) (D : ℕ) :=
  3 ≤ D ∧ Fixed G D ∧ minTwo G univ ∧
  (∃ e, D+1 ≤ (pair G univ e).card) ∧
  ∀ x, (atVertex G univ x).card ≤ 2 →
    ∃ e, addRow G univ x e ∧ (atVertex G univ (opposite G x e)).card = D ∧
      (atVertex G univ x ∩ atVertex G univ (opposite G x e)).card = 1

theorem structure_of (G : Multi n m) (bad : Bad G D) (fixed : Fixed G D) : Structure G D := by
  refine ⟨large G bad,fixed,?_,?_,?_⟩
  · intro x hx
    by_contra! h
    exact fixed x hx (leaf G bad.2.1.le _ (by omega))
  · by_contra! h
    exact bad.2.2 (BKWThresholdHeavy.light_graph G fun e => Nat.le_of_lt_succ (h e))
  · exact fun x h => tight G bad.2.1.le (large G bad) fixed (mem_univ x) h

theorem obstruction (G : Multi n m) (bp : Bip G) (degree : maxDegree G = D)
    (no : ¬ mixedChoosable G (D+2) (D+1)) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H D ∧ Structure H D := by
  obtain ⟨k,l,kn,lm,H,h,f⟩ := reduce_bad G ⟨bp,degree,no⟩
  exact ⟨k,l,kn,lm,H,h,structure_of H h f⟩

example : Fixed JMSWalkExamples.triangle 2 := by
  have eq : kernel JMSWalkExamples.triangle 4 3 = univ := by decide
  have h := (greatest JMSWalkExamples.triangle 4 3).1
  rw [eq] at h
  exact h

example : ¬ Fixed JMSWalkExamples.pair 3 := by
  intro h
  have full := (greatest JMSWalkExamples.pair 5 4).2 _ h
  have e : kernel JMSWalkExamples.pair 5 4 = ∅ := by decide
  rw [e] at full
  simpa using full (mem_univ (0 : Fin 2))

end MathPapers.Combinatorics.BKWThresholdObstruction
