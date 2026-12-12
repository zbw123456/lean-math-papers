import MathPapers.Combinatorics.BKWThresholdValentCases

/-! At the degree boundary, one strict inequality per outside component is exact for peeling. -/
namespace MathPapers.Combinatorics.BKWThresholdValentSlack
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  ERTCoreLists BKWSectionSevenQuestions BKWThresholdPressure
  BKWThresholdValent BKWThresholdValentPeel BKWSevenState
variable {n m D c : ℕ}

def outside (G : Multi n m) (D : ℕ) := univ \ top G D

def Slack (G : Multi n m) (D c : ℕ) :=
  ∀ x ∈ outside G D, ∃ y ∈ component G (outside G D) x, weight G univ y < D+c

theorem required (G : Multi n m) (peel : Peelable G D c) : Slack G D c := by
  intro x hx
  let C := component G (outside G D) x
  have info := component_spec G (outside G D) hx
  have ne : top G D ∪ C ≠ top G D := by
    intro eq
    exact (mem_sdiff.mp hx).2 (eq ▸ (mem_union_right (top G D) info.1))
  obtain ⟨y,hy,out,small⟩ := peel _ subset_union_left ne
  have yc : y ∈ C := (mem_union.mp hy).resolve_left out
  have sub : nbr G univ y ⊆ nbr G (top G D ∪ C) y := by
    intro z hz
    obtain ⟨_,rel⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_,rel⟩
    by_cases h : z ∈ top G D
    · exact mem_union_left _ h
    · exact mem_union_right _ (info.2.2 y yc z (mem_sdiff.mpr ⟨mem_univ _,h⟩) rel)
  exact ⟨y,yc,lt_of_le_of_lt (Nat.add_le_add_left (card_le_card sub) _) small⟩

theorem enough (G : Multi n m) (weak : ∀ x ∉ top G D, weight G univ x ≤ D+c)
    (slack : Slack G D c) : Peelable G D c := by
  intro S sub ne
  obtain ⟨x,hx,out⟩ := Set.exists_of_ssubset (show (↑(top G D) : Set (Fin n)) ⊂ (↑S : Set (Fin n)) from
    coe_ssubset.mpr ⟨sub,fun h => ne (Subset.antisymm h sub)⟩)
  have xo : x ∈ outside G D := mem_sdiff.mpr ⟨mem_univ _,out⟩
  by_contra! h
  have closed : ∀ a ∈ S, ∀ b ∈ outside G D, linked G a b → a ∈ outside G D → b ∈ S := by
    intro a ha b _ rel ao
    have low := h a ha (mem_sdiff.mp ao).2
    have high := weak a (mem_sdiff.mp ao).2
    unfold weight at low high
    have eq : nbr G S a = nbr G univ a :=
      eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (by omega)
    exact (mem_filter.mp (show b ∈ nbr G S a from eq.symm ▸ mem_filter.mpr ⟨mem_univ _,rel⟩)).1
  have info := component_spec G _ xo
  have all : component G (outside G D) x ⊆ S ∩ outside G D :=
    connected_subset G (component_connected G _ _) info.2.1 ⟨x,info.1,mem_inter.mpr ⟨hx,xo⟩⟩
      (fun a ha b hb rel => mem_inter.mpr ⟨closed a (mem_inter.mp ha).1 b hb rel (mem_inter.mp ha).2,hb⟩)
  obtain ⟨y,hy,low⟩ := slack x xo
  have big := h y (mem_inter.mp (all hy)).1 (mem_sdiff.mp (info.2.1 hy)).2
  have le : (nbr G S y).card ≤ (nbr G univ y).card := card_le_card (filter_subset_filter _ (subset_univ _))
  exact not_lt_of_ge (big.trans (Nat.add_le_add_left le _)) low

theorem iff_slack (G : Multi n m) (cap : maxDegree G ≤ D) (edge : D ≤ c+2) :
    Peelable G D c ↔ Slack G D c := by
  refine ⟨required G,enough G ?_⟩
  intro x out
  have ne : (star G x).card ≠ D := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := (BKWSectionSeven.degree_le_max G x).trans cap
  have le : (nbr G univ x).card ≤ (star G x).card := BKWThresholdAlternating.few G x
  unfold weight
  omega

theorem quartic (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 4) (slack : Slack G 4 2) :
    mixedChoosable G 6 4 ↔ twoOn G (top G 4) :=
  iff_choose G bp cap ((iff_slack G cap (c := 2) le_rfl).mpr slack)

end MathPapers.Combinatorics.BKWThresholdValentSlack
