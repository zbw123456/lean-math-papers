import MathPapers.Combinatorics.HMTNineLinear

/-! The N=9, (a,c)=(6,7) case on pp. 188–189 of Hanson–MacGillivray–Toft. -/
namespace MathPapers.Combinatorics.HMTNineSixSeven
open Finset HMTPartitionLayers HMTNineOverlap HMTNineLinear

theorem bad_bound (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) :
    (badFour U L univ).card ≤ 83 := by
  by_cases lin : linear L
  · exact (linear_bound U L nine hl lin).trans (by decide)
  · unfold linear at lin
    push_neg at lin
    obtain ⟨i,j,ne,big⟩ := lin
    exact heavy_bound U L nine hl ne big

theorem four_partition (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (R : Fin 7 → Finset ℕ) (nine : U.card=9)
    (hl : ∀ i, L i ⊆ U ∧ (L i).card=3) (hr : ∀ j, R j ⊆ U ∧ (R j).card=3) :
    ∃ A ⊆ U, A.card=4 ∧ (∀ i, ∃ z∈L i, z∈A) ∧ ∀ j, ∃ z∈R j, z∉A := by
  let B := badFour U L univ
  let F := univ.biUnion fun j => containingLayer U (R j) 4
  have left : B.card ≤ 83 := bad_bound U L nine hl
  have right : F.card ≤ 7*6 := by
    have le := card_biUnion_le_card_mul univ (fun j => containingLayer U (R j) 4) 6
      (fun j _ => (containing_count (hr j).1 4).le.trans (by rw [nine,(hr j).2]; decide))
    simpa only [card_univ,Fintype.card_fin,F] using le
  have total : (U.powersetCard 4).card = 126 := by rw [card_powersetCard,nine]; decide
  have lt : (B∪F).card < (U.powersetCard 4).card := by have := card_union_le B F; omega
  obtain ⟨A,hA⟩ := sdiff_nonempty_of_card_lt_card lt
  obtain ⟨layer,notBad⟩ := mem_sdiff.mp hA
  obtain ⟨sub,card⟩ := mem_powersetCard.mp layer
  refine ⟨A,sub,card,?_,?_⟩
  · intro i
    by_contra! h
    apply notBad
    apply mem_union_left
    apply mem_biUnion.mpr
    exact ⟨i,mem_univ _,mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨sub hz,fun mem => h z mem hz⟩,card⟩⟩
  · intro j
    by_contra! h
    have inside : R j ⊆ A := h
    apply notBad
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,?_⟩
    rw [containingLayer,if_pos (show (R j).card ≤ 4 by rw [(hr j).2]; decide)]
    apply mem_image.mpr
    refine ⟨A \ R j,mem_powersetCard.mpr ⟨sdiff_subset_sdiff sub (Subset.refl _),?_⟩,sdiff_union_of_subset inside⟩
    have count := card_sdiff_add_card_eq_card inside
    omega

theorem nine_six_seven (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (R : Fin 7 → Finset ℕ) (nine : U.card=9)
    (hl : ∀ i, L i ⊆ U ∧ (L i).card=3) (hr : ∀ j, R j ⊆ U ∧ (R j).card=3) : hits L R := by
  obtain ⟨A,_,_,l,r⟩ := four_partition U L R nine hl hr
  exact ⟨A,l,r⟩

end MathPapers.Combinatorics.HMTNineSixSeven
