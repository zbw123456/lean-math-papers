import MathPapers.Combinatorics.BKWSectionSeven

/-! The two conjectures as stated in the 1997 paper, §7, p. 202. -/
namespace MathPapers.Combinatorics.BKWSectionSevenQuestions

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWTotalColoring BKWSectionSeven

def mixedChoosable {n m : ℕ} (G : Multi n m) (vertices edges : ℕ) : Prop :=
  ∀ (V : Input n ℕ) (E : Input m ℕ), (∀ x, vertices ≤ (V.get x).toFinset.card) →
    (∀ e, edges ≤ (E.get e).toFinset.card) → ∃ w, totalLegal G V E w

def conjecture_C : Prop :=
  ∀ {n m : ℕ} (G : Multi n m), (∃ b, twoColor G univ b) →
    mixedChoosable G (maxDegree G + 2) (maxDegree G + 1)

def conjecture_D : Prop :=
  ∀ {n m : ℕ} (G : Multi n m), 4 ≤ maxDegree G →
    BKWSevenChoice.totalChoosable G (3 * maxDegree G / 2) ∧
      (connected G univ → ¬ completeGraph G → mixedChoosable G (maxDegree G) (3 * maxDegree G / 2))

end MathPapers.Combinatorics.BKWSectionSevenQuestions
