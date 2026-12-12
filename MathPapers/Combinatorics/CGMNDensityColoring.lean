import MathPapers.Combinatorics.CGMNDensityBoundary

/-! Colour the graph in its original numbering whenever some row order
passes the profile test. The actual solver accepts the original labels. -/
namespace MathPapers.Combinatorics.CGMNDensityColoring
open Finset CGMNShortRows CGMNColumnSelection CGMNShortDensity CGMNDensityProfile CGMNDensityBoundary
open CGMNProfileSearch CompleteTotalLists BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWTrimRows BKWColorLabels
variable {a t : ℕ} {C : Type*} [DecidableEq C]

theorem matrix (ht : a<t) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ) (N : Fin a → Fin t → Finset ℕ)
    (hl : ∀ i,t+2≤(L i).card) (hr : ∀ j,t≤(M j).card) (he : ∀ i j,t≤(N i j).card)
    (checks : hasProfile (long N)) : Nonempty (Coloring L M N) := by
  obtain ⟨p,found⟩ := checks
  exact CGMNRecognizedRectangle.reordered ht p L M N hl hr he ((CGMNColumnCorrect.decision _).2 found)

theorem trimmed_search (ht : a<t) (V : Input (a+t) ℕ) (E : Input (a*t) ℕ)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (h : hasProfile (usable a t E)) :
    ∃ z,(BKWTrimSearch.execute (graph a t) (t+2) (t+1) V E).answer=some z ∧ totalLegal (graph a t) V E z := by
  apply BKWTrimSearch.complete
  apply to_totalLegal
  apply Classical.choice
  apply matrix ht
  · intro i; exact room _ _ le_rfl (hl i)
  · intro j; exact room _ _ (by omega) (hr j)
  · intro i j; exact room _ _ (by omega) (he (edge i j))
  · change hasProfile (usable a t (table (t+1) E))
    rwa [trimmed]

theorem paint (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (h : hasProfile (usable a t E)) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z := by
  let V' := table (t+2) V
  let E' := table (t+1) E
  let S := support V' ++ support E'
  have vl : support V' ⊆ S := fun _ h => List.mem_append_left _ h
  have el : support E' ⊆ S := fun _ h => List.mem_append_right _ h
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.succeeds (graph a t) (fun U F => (BKWTrimSearch.execute (graph a t) (t+2) (t+1) U F).answer)
    V' E' (trimmed_search ht (encode S V') (encode S E') (fun i => by rw [cardinal S V' vl]; exact room _ _ le_rfl (hl i))
      (fun j => by rw [cardinal S V' vl]; exact room _ _ (by omega) (hr j))
      (fun e => by rw [cardinal S E' el]; exact room _ _ (by omega) (he e))
      (by rw [encoded _ S el,show usable a t E'=usable a t E from trimmed E]; exact h))
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem few_short (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (few : shortCount (usable a t E)<t) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z :=
  paint ht V E hl hr he ⟨_,total_checks _ ht few⟩

theorem with_common (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (h : ℕ) (good : h≤(common (usable a t E)).card)
    (density : a≤h ∨ (a-h)*shortCount (usable a t E)<a*(t-h)) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z :=
  paint ht V E hl hr he ⟨_,sorted_checks _ ht h good density⟩

end MathPapers.Combinatorics.CGMNDensityColoring
