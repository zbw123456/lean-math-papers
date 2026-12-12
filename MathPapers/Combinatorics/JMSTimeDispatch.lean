import MathPapers.Combinatorics.JMSTimeCases

/-! Follow the same dispatch tests as the colour solver. -/
namespace MathPapers.Combinatorics.JMSTimeDispatch
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWVariableLists BKWShannon JMSRunTable BKWCrownMultiCounts BKWSixClock
  BKWVertexClock JMSTimeBudget JMSTimeLocal JMSTimeCases BKWCoreSets BKWCoreTransfer
  BKWForestBundles JMSRunChoose
variable {n m q b : ℕ}

def stepM (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (non : 0 < n) (two : minTwo G univ) (recall : Recurse G V E)
    (small : Small q V E) (recM : RecurM q b recall) :
    Meter (fuel q (b+1)) (JMSRunChoose.step G V E hv he cap non two recall) := by
  unfold JMSRunChoose.step
  split
  next hs =>
    split
    next reg => exact JMSTimeCases.cubic G V E hv he recall small recM non hs reg
    next reg =>
      let x := JMSRunChoose.choose (fun i => (BKWCut.star G i).card ≠ 3) (by push_neg at reg; exact reg)
      let e := JMSRunChoose.choose (incident G x.val) (has_row G two x.val)
      exact JMSTimeCases.light G V E hv he cap recall recM x.val e.val e.property
        (by have := (star_le G x.val).trans cap; have := x.property; omega)
  next hs =>
    let x := JMSRunChoose.choose (fun i => ∃ j, linked G i j ∧ mult G i j = 2) (two_rows G cap two hs)
    let y := JMSRunChoose.choose (fun j => linked G x.val j ∧ mult G x.val j = 2) x.property
    let e := JMSRunChoose.choose (fun r => incident G x.val r ∧ ¬ incident G y.val r)
      (JMSBoundParallel.spare G two y.property.1)
    exact JMSTimeCases.parallel G V E hv he cap recall small recM x.val y.val e.val
      y.property.1 e.property.1 e.property.2 y.property.2

def coreM (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (small : Small q V E)
    (a : Answer (graph G) (BKWCoreInduced.takeInput (core G) V)
      (BKWCoreInduced.takeInput (BKWCoreSets.rows G (core G)) E))
    (sub : Meter (fuel q b) a) :
    Meter (fuel q (b+1)) (JMSRunRecursion.transfer G V E hv he cap a) :=
  let find := BKWCoreTime.findM G q n univ
  let after := BKWCoreTime.afterM G V E (core G) a.val.1 a.val.2 q
  ⟨⟨JMSRunRecursion.transfer G V E hv he cap a,
    fun _ => sub.clock () + 12*phase q + find.clock () + after.clock () + 1,by
      have := sub.bounded
      have := find.bounded
      have := after.bounded
      have := BKWCoreTime.overhead n m q small.1 small.2.1
      dsimp only
      rw [JMSTimeLocal.next]
      unfold layer
      omega⟩,rfl⟩

end MathPapers.Combinatorics.JMSTimeDispatch
