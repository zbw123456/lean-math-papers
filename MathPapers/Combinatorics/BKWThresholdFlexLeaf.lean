import MathPapers.Combinatorics.BKWThresholdFlexLists

/-! A tight acyclic outside component must send many distinct links to full-degree vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdFlexLeaf
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring BKWThresholdDrop BKWThresholdPalette BKWVertexPaint
  BKWThresholdPiece BKWThresholdValent BKWThresholdValentSlack BKWThresholdPressure
  BKWThresholdFlex BKWSectionSevenQuestions ERTCoreLists
variable {n m D c : ℕ}

theorem exact (G : Multi n m) (cap : maxDegree G ≤ D) (edge : D ≤ c+2)
    {x} (out : x ∉ top G D) (tight : D+c ≤ weight G univ x) :
    D = c+2 ∧ (star G x).card = c+1 ∧ (nbr G univ x).card = c+1 := by
  have ne : (star G x).card ≠ D := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := (BKWSectionSeven.degree_le_max G x).trans cap
  have le : (nbr G univ x).card ≤ (star G x).card := BKWThresholdAlternating.few G x
  unfold weight at tight
  omega

theorem leaf (G : Multi n m) (cap : maxDegree G ≤ D) (edge : D ≤ c+2)
    (fail : ¬ Flexible G D c) :
    D = c+2 ∧ ∃ x ∈ outside G D, (star G x).card = c+1 ∧ (nbr G univ x).card = c+1 ∧
      (nbr G (outside G D) x).card ≤ 1 ∧ c ≤ (nbr G (top G D) x).card := by
  unfold Flexible at fail
  push_neg at fail
  obtain ⟨r,hr,tight,forest⟩ := fail
  let S := component G (outside G D) r
  have info := component_spec G _ hr
  have small : ¬ minTwo G S := fun h => forest ⟨S,Subset.refl _,⟨r,info.1⟩,h⟩
  unfold minTwo at small
  push_neg at small
  obtain ⟨x,hx,few⟩ := small
  have out := info.2.1 hx
  obtain ⟨eq,a,b⟩ := exact G cap edge (mem_sdiff.mp out).2 (tight x hx)
  have le : nbr G (outside G D) x ⊆ nbr G S x := by
    intro y h
    obtain ⟨hy,rel⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨info.2.2 x hx y hy rel,rel⟩
  have one := card_le_card le
  have sum := nbr_split G univ (top G D) (subset_univ _) x
  change (nbr G (outside G D) x).card + _ = _ at sum
  exact ⟨eq,x,out,a,b,by omega,by omega⟩

theorem limit (G : Multi n m) (cap : maxDegree G ≤ D) (edge : D ≤ c+2)
    (small : ∀ x ∈ outside G D, (nbr G (top G D) x).card < c) : Flexible G D c := by
  by_contra fail
  obtain ⟨_,x,hx,_,_,_,many⟩ := leaf G cap edge fail
  exact not_lt_of_ge many (small x hx)

theorem quartic (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 4)
    (small : ∀ x ∈ outside G 4, (nbr G (top G 4) x).card ≤ 1) :
    mixedChoosable G 6 4 ↔ twoOn G (top G 4) :=
  BKWThresholdFlexLists.quartic G bp cap (limit G cap le_rfl fun x hx => Nat.lt_succ_of_le (small x hx))

end MathPapers.Combinatorics.BKWThresholdFlexLeaf
