import MathPapers.Combinatorics.JMSTimeLocal

/-! Meters indexed by the exact value of each proper-row branch. -/
namespace MathPapers.Combinatorics.JMSTimeCases
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWVariableLists BKWShannon JMSRunTable BKWCrownMultiCounts BKWSixClock
  BKWVertexClock JMSTimeBudget JMSTimeLocal
variable {n m q b : ℕ}

abbrev RecurM {G : Multi n m} {V : Input n ℕ} {E : Input m ℕ} (q b : ℕ) (recall : Recurse G V E) :=
  ∀ A proper, Meter (fuel q b) (recall A proper)

variable (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (recall : Recurse G V E) (small : Small q V E) (recM : RecurM q b recall)

def light (x : Fin n) (e : Fin m) (hit : incident G x e) (low : (BKWCut.star G x).card ≤ 2) :
    Meter (fuel q (b+1)) (JMSRunCases.light G V E hv he cap recall x e hit low) :=
  let r := recM _ (JMSLocalLight.smaller x e)
  ⟨⟨JMSRunCases.light G V E hv he cap recall x e hit low,
    fun _ => r.clock () + 16*phase q,by
      have := r.bounded
      dsimp only
      rw [JMSTimeLocal.next]
      unfold layer
      omega⟩,rfl⟩

def parallel (x y : Fin n) (e : Fin m) (link : linked G x y) (hit : incident G x e)
    (far : ¬ incident G y e) (double : mult G x y = 2) :
    Meter (fuel q (b+1)) (JMSRunCases.parallel G V E hv he cap recall x y e link hit far double) :=
  let D := JMSLocalParallel.deleted G x y e
  let r := recM _ (JMSRunCases.smaller G x y e)
  ⟨⟨JMSRunCases.parallel G V E hv he cap recall x y e link hit far double,
    fun _ => r.clock () + 16*phase q + clusterCost q D V E,by
      have := r.bounded
      have := cluster_bound V E small D (JMSLocalParallel.size G link far double).le
      dsimp only
      rw [JMSTimeLocal.next]
      unfold layer
      omega⟩,rfl⟩

def cubic (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (BKWCut.star G x).card = 3) :
    Meter (fuel q (b+1)) (JMSRunCases.cubic G V E hv he recall non hs reg) :=
  let F := (JMSWalkFrame.build G non hs reg).2
  let D := JMSPasteLayout.deleted F
  let r := recM _ (JMSPasteLayout.proper_subset F)
  let w := JMSRunTable.restrict G V E recall Dᶜ (JMSPasteLayout.preserve F)
    (JMSPasteLayout.proper_subset F)
  ⟨⟨JMSRunCases.cubic G V E hv he recall non hs reg,
    fun _ => r.clock () + 24*phase q + (JMSWalkWork.ticks G n + cycleCost F V E w.val + 1)*phase q,by
      have := r.bounded
      have le := Nat.mul_le_mul_right (phase q) (Nat.succ_le_succ (Nat.add_le_add
        (walk_bound G small.1 small.2.1) (cycle_bound F V E w.val small)))
      simp only [Nat.succ_eq_add_one] at le
      dsimp only
      rw [JMSTimeLocal.next]
      unfold layer
      omega⟩,rfl⟩

end MathPapers.Combinatorics.JMSTimeCases
