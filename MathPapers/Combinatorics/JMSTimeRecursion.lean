import MathPapers.Combinatorics.JMSTimeDispatch

/-! Composition over the exact fuel recursion. Each nonempty branch has just one recursive meter. -/
namespace MathPapers.Combinatorics.JMSTimeRecursion
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWVariableLists BKWShannon JMSRunTable BKWSixClock BKWVertexClock JMSTimeBudget
  JMSTimeLocal JMSTimeDispatch BKWCoreSets BKWCoreTransfer BKWCoreReduction BKWCoreInduced
  JMSRunRecursion BKWCrownSplitFirst BKWCrownEdgeRows
variable {n m q : ℕ}

def belowM (q : ℕ) : (b : ℕ) → ∀ {n m : ℕ} (size : n+m < b) (G : Multi n m)
    (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E) (cap : maxDegree G ≤ 3),
    Small q V E → Meter (fuel q b) (below b size G V E hv he cap)
  | 0, _, _, h, _, _, _, _, _, _, _ => (Nat.not_lt_zero _ h).elim
  | b+1, n, m, size, G, V, E, hv, he, cap, small => by
    rw [below]
    split
    next non =>
      split
      next two =>
        refine stepM G V E hv he cap non two _ small ?_
        intro A proper
        exact belowM q b (by have := size_lt A proper; omega) (select G A) V (takeInput A E)
          hv (wide_take E he A) ((JMSBoundRows.select_bound G A).trans cap)
          (JMSTimeBudget.rows V E small A)
      next low =>
        refine coreM G V E hv he cap small _ ?_
        exact belowM q b (by
          have := BKWCrownWitnessCore.smaller G low
          have := size_le (BKWCoreSets.rows G (core G))
          omega) (graph G) (takeInput (core G) V) (takeInput (BKWCoreSets.rows G (core G)) E)
          (wide_take V hv _) (wide_take E he _) ((max_induced G _).trans cap)
          (JMSTimeBudget.induced V E small _ _)
    next none =>
      exact up (charge (phase q) (JMSRunRecursion.empty G V E none)) (by
        rw [JMSTimeLocal.next]
        unfold layer
        omega)

def runM (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E) :
    Meter (fuel q (n+m+1) + phase q) (JMSRunAPI.run G V E) := by
  unfold JMSRunAPI.run
  split
  next ok =>
    let sub := belowM q (n+m+1) (Nat.lt_succ_self _) G V E ok.1 ok.2.1 ok.2.2 small
    exact ⟨⟨some sub.value.val,fun _ => sub.clock () + phase q,
      Nat.add_le_add_right sub.bounded _⟩,congrArg (fun r => some r.val) sub.agrees⟩
  next => exact up (charge (phase q) none) (by omega)

end MathPapers.Combinatorics.JMSTimeRecursion
