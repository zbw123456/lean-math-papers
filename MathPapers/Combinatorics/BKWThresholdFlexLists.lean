import MathPapers.Combinatorics.BKWThresholdFlex

/-! Exact top-valency criterion when each lower component has slack or a cycle. -/
namespace MathPapers.Combinatorics.BKWThresholdFlexLists
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring BKWThresholdDrop BKWThresholdPalette MZNCompleteBipartite
  BKWThresholdPiece BKWThresholdValent BKWThresholdValentSlack BKWThresholdPressure
  BKWThresholdFlex BKWSectionSevenQuestions ERTCoreLists
variable {n m D c : ℕ}

theorem extend (G : Multi n m) (bp : Bip G) (weak : ∀ x ∉ top G D, weight G univ x ≤ D+c)
    (flex : Flexible G D c) (ok : Choose G (top G D) c)
    (V : Input n ℕ) (hv : ∀ x, D+c ≤ (V.get x).toFinset.card)
    (E : Input m ℕ) (w : Vector ℕ m) (good : BKWDecomposition.coloring G E w) :
    ∃ v, totalLegal G V E (v,w) := by
  obtain ⟨v,h⟩ := complete G bp (residual G V w) (fun x => (hv x).trans (residual_count G V w x))
    weak flex ok
  exact ⟨v,extend_edges G V E v w good h⟩

theorem weak_bound (G : Multi n m) (cap : maxDegree G ≤ D) (edge : D ≤ c+2)
    (x) (out : x ∉ top G D) : weight G univ x ≤ D+c := by
  have ne : (star G x).card ≠ D := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := (BKWSectionSeven.degree_le_max G x).trans cap
  have le : (nbr G univ x).card ≤ (star G x).card := BKWThresholdAlternating.few G x
  unfold weight
  omega

theorem iff_choose (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D) (edge : D ≤ c+2)
    (flex : Flexible G D c) : mixedChoosable G (D+c) D ↔ Choose G (top G D) c := by
  refine ⟨forced G,?_⟩
  intro ok V E hv he
  obtain ⟨w,_,good⟩ := edgeStage_correct G E bp (fun e => cap.trans (he e))
  obtain ⟨v,h⟩ := extend G bp (weak_bound G cap edge) flex ok V hv E w good
  exact ⟨(v,w),h⟩

theorem quartic (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 4) (flex : Flexible G 4 2) :
    mixedChoosable G 6 4 ↔ twoOn G (top G 4) :=
  iff_choose G bp cap le_rfl flex

end MathPapers.Combinatorics.BKWThresholdFlexLists
