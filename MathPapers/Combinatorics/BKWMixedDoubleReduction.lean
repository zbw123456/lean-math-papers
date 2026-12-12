import MathPapers.Combinatorics.BKWMixedDoubleLift
import MathPapers.Combinatorics.BKWCubicSmallOrder

/-! Regular hosts suffice at each fixed budget. The simple subcubic case uses the support core first. -/
namespace MathPapers.Combinatorics.BKWMixedDoubleReduction
open Finset BKWCut BKWMixedDouble BKWShannon BKWThresholdDrop BKWVertexGraph
  BKWCoreSets BKWRectangleSubgraphs BKWSectionSevenQuestions BKWCoreReduction
variable {n m D a b : ℕ}

def RegularCase (D a b : ℕ) :=
  ∀ {i j : ℕ} (H : Multi i j), Bip H → (∀ x, (star H x).card = D) → mixedChoosable H a b

def BoundedCase (D a b : ℕ) :=
  ∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H ≤ D → mixedChoosable H a b

theorem fixed : BoundedCase D a b ↔ RegularCase D a b := by
  constructor
  · intro h i j H bp reg
    exact h H bp (Finset.sup_le fun x _ => (reg x).le)
  · intro h i j H bp cap
    exact BKWMixedDoubleLift.restrict H D (h _ (bipartite H D bp) (regular H cap))

theorem global_iff :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ d, RegularCase d (d+2) (d+1)) := by
  constructor
  · intro h d i j H bp reg
    have cap : maxDegree H ≤ d := Finset.sup_le fun x _ => (reg x).le
    exact monotone_lists H (h H bp) (by omega) (by omega)
  · intro h i j H bp
    exact fixed.mpr (h (maxDegree H)) H bp le_rfl

theorem cubic :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → maxDegree H ≤ 3 →
      mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔ RegularCase 3 5 4 := by
  constructor
  · intro h i j H bp reg
    have cap : maxDegree H ≤ 3 := Finset.sup_le fun x _ => (reg x).le
    exact monotone_lists H (h H bp cap) (by omega) (by omega)
  · intro h i j H bp cap
    by_cases low : maxDegree H ≤ 2
    · exact small H bp low le_rfl
    have eq : maxDegree H = 3 := by omega
    rw [eq]
    exact fixed.mpr h H bp cap

theorem simple_cubic :
    (∀ {i j : ℕ} (H : Multi i j), Bip H → simple H → maxDegree H ≤ 3 →
      mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔
    (∀ {i j : ℕ} (H : Multi i j), Bip H → simple H → (∀ x, (star H x).card = 3) →
      mixedChoosable H 5 4) := by
  constructor
  · intro h i j H bp hs reg
    have cap : maxDegree H ≤ 3 := Finset.sup_le fun x _ => (reg x).le
    exact monotone_lists H (h H bp hs cap) (by omega) (by omega)
  · intro h i j H bp hs cap
    by_cases low : maxDegree H ≤ 2
    · exact small H bp low le_rfl
    have eq : maxDegree H = 3 := by omega
    rw [eq]
    apply BKWCoreTransfer.lift_mixed H cap
    let K := BKWCoreTransfer.graph H
    have hk : simple K := BKWCubicSmallOrder.induced_simple H (core H) hs
    have deg : maxDegree K ≤ 3 := (max_induced H (core H)).trans cap
    apply BKWMixedDoubleLift.restrict K 3
    exact h _ (bipartite K 3 (core_bipartite H bp))
      (BKWMixedDoubleSimple.cubic K hk (core_minimum H)) (regular K deg)

end MathPapers.Combinatorics.BKWMixedDoubleReduction
