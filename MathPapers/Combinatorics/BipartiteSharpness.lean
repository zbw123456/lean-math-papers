import MathPapers.Combinatorics.CycleTriangleColoring

open MathPapers.Combinatorics.CycleTriangleColoring

namespace MathPapers.Combinatorics.AlonBipartiteSharp

/-- Two vertices on the left and four vertices indexed by their two forbidden choices on the right. -/
def graph : SimpleGraph (Fin 2 ⊕ (Fin 2 × Fin 2)) where
  Adj a b := a.isLeft ≠ b.isLeft
  symm _ _ h := h.symm
  loopless _ h := h rfl

def obstructingLists : Fin 2 ⊕ (Fin 2 × Fin 2) → Finset ℤ
  | .inl i => if i = 0 then {0,1} else {2,3}
  | .inr (i,j) => {(i.val : ℤ), (j.val : ℤ) + 2}

theorem obstruction_size (v) : (obstructingLists v).card = 2 := by
  revert v
  decide

theorem no_two_lists : ¬ FromLists graph 2 := by
  intro h
  obtain ⟨c, hc, proper⟩ := h obstructingLists obstruction_size
  have left₀ : ∃ i : Fin 2, c (.inl 0) = (i.val : ℤ) := by
    rcases (show c (.inl 0) = 0 ∨ c (.inl 0) = 1 by simpa [obstructingLists] using hc (.inl 0)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have left₁ : ∃ j : Fin 2, c (.inl 1) = (j.val : ℤ)+2 := by
    rcases (show c (.inl 1) = 2 ∨ c (.inl 1) = 3 by simpa [obstructingLists] using hc (.inl 1)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨i, hi⟩ := left₀
  obtain ⟨j, hj⟩ := left₁
  have hr := hc (.inr (i,j))
  simp only [obstructingLists, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h
  · exact proper (.inl 0) (.inr (i,j)) (by change true ≠ false; decide) (hi.trans h.symm)
  · exact proper (.inl 1) (.inr (i,j)) (by change true ≠ false; decide) (hj.trans h.symm)

/-- Sharpness after 7.4. Once the left colors are chosen, each right list has at most
two forbidden colors. Lists of size two can simultaneously obstruct all four pairs. -/
theorem choice_number_K24 : IsLeast {k | FromLists graph k} 3 := by
  classical
  constructor
  · intro L hL
    have left (i : Fin 2) : (L (.inl i)).Nonempty := Finset.card_pos.mp (by rw [hL]; decide)
    choose c hc using left
    have right (j : Fin 2 × Fin 2) : ∃ x ∈ L (.inr j), x ∉ ({c 0, c 1} : Finset ℤ) := by
      by_contra! h
      have hle := Finset.card_le_card h
      have hpair := Finset.card_insert_le (c 0) ({c 1} : Finset ℤ)
      rw [hL] at hle
      simp only [Finset.card_singleton] at hpair
      omega
    choose d hd hd' using right
    refine ⟨Sum.elim c d, ?_, ?_⟩
    · rintro (i | j)
      · exact hc i
      · exact hd j
    · have hne (i j) : c i ≠ d j := by
        intro he
        apply hd' j
        rw [← he]
        fin_cases i <;> simp
      rintro (i | j) (u | v) huv
      · exact (huv rfl).elim
      · exact hne i v
      · exact (hne u j).symm
      · exact (huv rfl).elim
  · intro k hk
    apply Nat.le_of_not_lt
    intro hlt
    apply no_two_lists
    intro L hL
    choose T hT hcard using fun v => Finset.exists_subset_card_eq
      (s := L v) (show k ≤ (L v).card by rw [hL]; omega)
    obtain ⟨c, hc, hproper⟩ := hk T hcard
    exact ⟨c, fun v => hT v (hc v), hproper⟩

end MathPapers.Combinatorics.AlonBipartiteSharp
