import MathPapers.Combinatorics.BKWFourShoreFive

/-! A spare edge colour allows any prescribed incidence to be fixed.
Consequently tight residual vertex lists force containment of all incident lists. -/
namespace MathPapers.Combinatorics.BKWTenFourForce

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWDecomposition
open MZNCompleteBipartite BKWShorePrecolor
variable {n m : ℕ}

theorem avoid_color (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (cap : ∀ x, (star G x).card ≤ 4) (E : Input m ℕ)
    (he : ∀ i, 5 ≤ (E.get i).toFinset.card) (c : ℕ) :
    ∃ w, coloring G E w ∧ ∀ i, w.get i ≠ c := by
  let L := edgeLists G (fun _ => false) (fun _ => c) E
  have room (i) : endpointMax G i ≤ (L.get i).toFinset.card := by
    unfold L
    rw [edge_palette]
    apply (max_le (cap _) (cap _)).trans
    exact (by have := he i; omega : 4 ≤ (E.get i).toFinset.card - 1).trans
      pred_card_le_card_erase
  obtain ⟨w,_,hw⟩ := local_edges G L bp room
  have keep (i) := (edge_mem G (fun _ => false) (fun _ => c) E i _).mp (hw.1 i)
  exact ⟨w, ⟨fun i => (keep i).1, hw.2⟩, fun i => (keep i).2⟩

theorem prescribe (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (cap : ∀ x, (star G x).card ≤ 4) (E : Input m ℕ)
    (he : ∀ i, 5 ≤ (E.get i).toFinset.card) (i : Fin m) (c : ℕ) (hc : c ∈ E.get i) :
    ∃ w, coloring G E w ∧ w.get i = c := by
  obtain ⟨w,hw,avoid⟩ := avoid_color G bp cap E he c
  refine ⟨Vector.ofFn (fun j => if j=i then c else w.get j), ⟨?_,?_⟩, by simp [BKWRegularize.row_get]⟩
  · intro j
    rw [BKWRegularize.row_get]
    split
    · subst j; exact hc
    · exact hw.1 _
  · intro j k adj eq
    simp only [BKWRegularize.row_get] at eq
    split_ifs at eq with h j' k'
    · exact h.trans j'.symm
    · exact (avoid k eq.symm).elim
    · exact (avoid j eq).elim
    · exact hw.2 j k adj eq

theorem tight (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (cap : ∀ x, (star G x).card ≤ 4) (V : Input n ℕ) (E : Input m ℕ)
    (he : ∀ i, 5 ≤ (E.get i).toFinset.card) (x : Fin n) (hv : 6 ≤ (V.get x).toFinset.card)
    (small : ∀ w, coloring G E w → ((residual G V w).get x).toFinset.card = 2) :
    (V.get x).toFinset.card = 6 ∧ ∀ i, incident G x i → (E.get i).toFinset ⊆ (V.get x).toFinset := by
  constructor
  · obtain ⟨w,hw,_⟩ := avoid_color G bp cap E he 0
    have := residual_count G V w x
    have := small w hw
    have := cap x
    omega
  · intro i hi c hc
    obtain ⟨w,hw,eq⟩ := prescribe G bp cap E he i c (List.mem_toFinset.mp hc)
    by_contra out
    have usedC : c ∈ used G w x := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩
    have bound : (used G w x).card ≤ 4 := card_image_le.trans (cap x)
    have cover : (V.get x).toFinset ⊆ ((residual G V w).get x).toFinset ∪ (used G w x).erase c := by
      intro z hz
      by_cases h : z ∈ used G w x
      · exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩)
      · exact mem_union_left _ (List.mem_toFinset.mpr ((residual_mem G V w x z).mpr ⟨List.mem_toFinset.mp hz,h⟩))
    have rem := (card_le_card cover).trans (card_union_le _ _)
    rw [small w hw,card_erase_of_mem usedC] at rem
    omega

end MathPapers.Combinatorics.BKWTenFourForce
