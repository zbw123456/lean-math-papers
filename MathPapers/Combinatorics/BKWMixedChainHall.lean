import MathPapers.Combinatorics.BKWMixedDoubleReduction

/-! Four-item Hall certificates and a protected pair of colours at an inner terminal. -/
namespace MathPapers.Combinatorics.BKWMixedChainHall
open Finset
variable {I : Type} [DecidableEq I]

theorem hall (B : Finset I) (P : I → Finset ℕ) {x y : I}
    (four : B.card = 4) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (small : ∀ i ∈ B, 2 ≤ (P i).card) (a : 3 ≤ (P x).card) (b : 3 ≤ (P y).card)
    (wide : 4 ≤ (P x ∪ P y).card) :
    ∃ f : I → ℕ, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ P i := by
  let F : ↥B → Finset ℕ := fun i => P i
  have test (A : Finset ↥B) : A.card ≤ (A.biUnion F).card := by
    rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have le (j) (hj : j ∈ A) : (P j.val).card ≤ (A.biUnion F).card :=
      card_le_card fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩
    have room := (small i i.property).trans (le i hi)
    let u : ↥B := ⟨x,hx⟩
    let v : ↥B := ⟨y,hy⟩
    have eq : (univ : Finset ↥B).card = 4 := by simp [four]
    have bound := card_le_card (show A ⊆ univ from subset_univ _)
    by_cases au : u ∈ A
    · by_cases av : v ∈ A
      · have sub : P x ∪ P y ⊆ A.biUnion F := union_subset
          (fun _ h => mem_biUnion.mpr ⟨u,au,h⟩) (fun _ h => mem_biUnion.mpr ⟨v,av,h⟩)
        exact le_trans (by omega : A.card ≤ 4) (wide.trans (card_le_card sub))
      have := a.trans (le u au)
      have := card_lt_card (show A ⊂ univ from ssubset_iff_of_subset (subset_univ A) |>.mpr ⟨v,mem_univ _,av⟩)
      omega
    · by_cases av : v ∈ A
      · have := b.trans (le v av)
        have := card_lt_card (show A ⊂ univ from ssubset_iff_of_subset (subset_univ A) |>.mpr ⟨u,mem_univ _,au⟩)
        omega
      have nv : u ≠ v := fun h => ne (congrArg Subtype.val h)
      have more := card_le_card (subset_univ (insert u (insert v A)))
      rw [card_insert_of_not_mem (by simp [nv,au]),card_insert_of_not_mem av] at more
      omega
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp test
  let g (i : I) := if h : i ∈ B then f ⟨i,h⟩ else 0
  refine ⟨g,?_,?_⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val (inj (show f ⟨i,hi⟩ = f ⟨j,hj⟩ by simpa [g,show i ∈ B from hi,show j ∈ B from hj] using eq))
  · intro i hi; simpa [g,hi,F] using mem ⟨i,hi⟩

theorem protect (X Y R : Finset ℕ) (a : 3 ≤ X.card) (b : 5 ≤ Y.card) (c : 3 ≤ R.card) :
    ∃ t ∈ R, ∀ z, 4 ≤ (X ∪ (Y.erase t).erase z).card := by
  by_cases big : 4 ≤ X.card
  · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < R.card)
    exact ⟨t,ht,fun _ => big.trans (card_le_card subset_union_left)⟩
  have le : Y.card ≤ (Y \ X).card + X.card := card_le_card_sdiff_add_card
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (by omega : 1 < (Y \ X).card)
  obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({u,v} : Finset ℕ).card < R.card from lt_of_le_of_lt card_le_two c)
  refine ⟨t,ht,fun z => ?_⟩
  have extra : ∃ w ∈ (Y.erase t).erase z, w ∉ X := by
    by_cases eq : u = z
    · exact ⟨v,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by simp at out; omega,(mem_sdiff.mp hv).1⟩⟩,
        (mem_sdiff.mp hv).2⟩
    · exact ⟨u,mem_erase.mpr ⟨eq,mem_erase.mpr ⟨by simp at out; omega,(mem_sdiff.mp hu).1⟩⟩,
        (mem_sdiff.mp hu).2⟩
  obtain ⟨w,hw,h⟩ := extra
  have inc := card_lt_card (ssubset_iff_of_subset (show X ⊆ X ∪ (Y.erase t).erase z from subset_union_left)
    |>.mpr ⟨w,mem_union_right _ hw,h⟩)
  omega

end MathPapers.Combinatorics.BKWMixedChainHall
