import MathPapers.Combinatorics.BKWThresholdMeter

/-! Running time for an explicit sufficient test for the mixed budgets. -/
namespace MathPapers.Combinatorics.BKWThresholdCorollary
open BKWCut BKWVariableLists BKWTotalColoring BKWThresholdAPI BKWMachine JMSTimeBudget
  BKWThresholdMeter BKWShannon BKWThresholdTransfer
variable {n m a b D : ℕ}
variable (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ)

def execute : Work (bound n m (input V E #v[])) (Option (Vector ℕ n × Vector ℕ m)) :=
  (measured G a b V E).toWork

theorem agrees : (execute G a b V E).value = run G a b V E :=
  (measured G a b V E).agrees

theorem time_bound : (execute G a b V E).clock () ≤ 1002000000*(input V E #v[]+1)^22 :=
  (measured G a b V E).bounded.trans (polynomial (initial V E #v[]).2.2.2)

theorem guarantee (ok : Allowed G a b V E) :
    (∃ w, (execute G a b V E).value = some w ∧ totalLegal G V E w) ∧
    (execute G a b V E).clock () ≤ 1002000000*(input V E #v[]+1)^22 := by
  rw [agrees]
  exact ⟨success G V E ok,time_bound G a b V E⟩

theorem mixed (large : 4 ≤ D) (cap : maxDegree (graph G (D+2) (D+1)) ≤ 3)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) :
    (∃ w, (execute G (D+2) (D+1) V E).value = some w ∧ totalLegal G V E w) ∧
    (execute G (D+2) (D+1) V E).clock () ≤ 1002000000*(input V E #v[]+1)^22 :=
  guarantee G _ _ V E ⟨by omega,by omega,hv,he,cap⟩

end MathPapers.Combinatorics.BKWThresholdCorollary
