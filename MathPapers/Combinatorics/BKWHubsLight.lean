import MathPapers.Combinatorics.BKWHubsBalance

/-! A strict bound on individual bundles suffices. The exact test
allows either sign for a component's boundary discrepancy. -/
namespace MathPapers.Combinatorics.BKWHubsLight
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon
open BKWBouquetBalance BKWHubsBalance
variable {n m : ℕ}

def hits (G : Multi n m) (H D : Nodes n) := ∃ y∈D, ∃ z∈H, linked G y z

def clear (G : Multi n m) (H : Nodes n) := ∀ x∈univ \ H,
  let D := component G (univ \ H) x
  hits G H D → 2 * boundary H D (mult G) ≠ maxDegree G * boundary H D (simpleWeight G)

def light (G : Multi n m) (H : Nodes n) :=
  ∀ z∈H, ∀ y, linked G y z → 2 * mult G y z < maxDegree G

theorem strict (G : Multi n m) (H D : Nodes n) (low : light G H) (meet : hits G H D) :
    2 * boundary H D (mult G) < maxDegree G * boundary H D (simpleWeight G) := by
  have cmp (y z) (hz : z∈H) :
      2 * mult G y z ≤ maxDegree G * simpleWeight G y z := by
    by_cases h : linked G y z
    · simpa [simpleWeight,h] using (low z hz y h).le
    · have eq := Nat.eq_zero_of_not_pos (fun p => h (((mult_ok G).2 y z).mp p))
      simp [eq]
  unfold boundary
  simp only [Finset.mul_sum]
  apply sum_lt_sum (fun y _ => sum_le_sum (fun z hz => cmp y z hz))
  obtain ⟨y,hy,z,hz,h⟩ := meet
  refine ⟨y,hy,sum_lt_sum (fun t ht => cmp y t ht) ⟨z,hz,?_⟩⟩
  simpa [simpleWeight,h] using low z hz y h

theorem light_clear (G : Multi n m) (H : Nodes n) (low : light G H) : clear G H :=
  fun _ _ meet => (strict G H _ low meet).ne

end MathPapers.Combinatorics.BKWHubsLight
