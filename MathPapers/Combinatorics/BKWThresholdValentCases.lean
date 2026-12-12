import MathPapers.Combinatorics.BKWThresholdValentPeel

/-! Exact mixed-list equivalences on bipartite regular and subcubic inputs. -/
namespace MathPapers.Combinatorics.BKWThresholdValentCases
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  ERTCoreLists BKWThresholdDrop BKWSectionSevenQuestions BKWThresholdPressure
  BKWThresholdValent BKWThresholdValentPeel BKWSevenState
variable {n m D c : ℕ}

theorem large (G : Multi n m) (cap : maxDegree G ≤ D) (slack : D ≤ c+1) :
    Peelable G D c := by
  apply pointwise
  intro x out
  have ne : (star G x).card ≠ D := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := (BKWSectionSeven.degree_le_max G x).trans cap
  have le : (nbr G univ x).card ≤ (star G x).card := BKWThresholdAlternating.few G x
  unfold weight
  omega

theorem iff_large (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D) (slack : D ≤ c+1) :
    mixedChoosable G (D+c) D ↔ Choose G (top G D) c :=
  iff_choose G bp cap (large G cap slack)

theorem subcubic (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3) :
    mixedChoosable G 5 3 ↔ twoOn G (top G 3) :=
  iff_large G bp cap (c := 2) le_rfl

theorem regular (G : Multi n m) (bp : Bip G) (reg : ∀ x, (star G x).card = D) (c : ℕ) :
    mixedChoosable G (D+c) D ↔ Choose G univ c := by
  have eq : top G D = univ := eq_univ_of_forall (fun x => mem_filter.mpr ⟨mem_univ _,reg x⟩)
  have cap : maxDegree G ≤ D := Finset.sup_le fun x _ => (reg x).le
  have peel : Peelable G D c := pointwise G (fun x out => (out (eq ▸ mem_univ x)).elim)
  rw [iff_choose G bp cap peel,eq]

theorem five_each (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (few : ∀ x ∈ top G 3, (component G (top G 3) x).card ≤ 5) : mixedChoosable G 5 3 :=
  (subcubic G bp cap).mpr (BKWThresholdComponents.glue G _ fun x hx =>
    BKWThresholdComponents.small G bp _ (few x hx))

end MathPapers.Combinatorics.BKWThresholdValentCases
