import MathPapers.Combinatorics.BKWThresholdMinimal

/-! No alternating shore with bounded low degrees and enough returning rows. -/
namespace MathPapers.Combinatorics.BKWThresholdAlternating
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWThresholdCut
  BKWCoreInduced BKWSectionSevenQuestions BKWThresholdDrop BKWThresholdMinimal
variable {n m k D : ℕ}

def Shore (G : Multi n m) (S : Nodes n) (k : ℕ) :=
  (∀ x ∉ S, degree G univ x ≤ k) ∧
  ∀ e ∈ batchRows G S, ∃ x y,
    ((x = G.first.get e ∧ y = G.second.get e) ∨ (x = G.second.get e ∧ y = G.first.get e)) ∧
    x ∉ S ∧ y ∈ S ∧ k ≤ degree G (batchRows G S) y

theorem few (G : Multi n m) (x) : (nbr G univ x).card ≤ degree G univ x := by
  apply (BKWThresholdSupport.neighbors G univ (mem_univ x)).trans
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem condition (G : Multi n m) (cap : maxDegree G ≤ D) (half : 2*k ≤ D+1)
    {S} (shore : Shore G S k) : Condition G D S := by
  constructor
  · intro x hx
    have := few G x
    have := shore.1 x hx
    omega
  · intro e he
    obtain ⟨x,y,h,hx,hy,b⟩ := shore.2 e he
    have := shore.1 x hx
    have := (degree_le G univ y).trans cap
    exact ⟨x,y,h,hx,hy,by omega⟩

theorem excluded (G : Multi n m) (cap : maxDegree G ≤ D) (avoid : Avoid G D)
    (half : 2*k ≤ D+1) {S} (shore : Shore G S k) : S = univ :=
  avoid S (condition G cap half shore)

theorem alternating_two (G : Multi n m) (cap : maxDegree G ≤ D) (avoid : Avoid G D)
    (large : 3 ≤ D) {S} (proper : S ≠ univ) : ¬ Shore G S 2 :=
  fun shore => proper (excluded G cap avoid (by omega) shore)

theorem drop (G : Multi n m) (cap : maxDegree G ≤ D) {S} (ok : Condition G D S)
    (bp : Bip (induced G S)) (low : maxDegree (induced G S) < D) : mixedChoosable G (D+2) (D+1) :=
  BKWThresholdBatch.transfer G cap ok (slack _ bp low)

end MathPapers.Combinatorics.BKWThresholdAlternating
