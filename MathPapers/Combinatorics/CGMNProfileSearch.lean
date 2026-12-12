import MathPapers.Combinatorics.CGMNShortRows
import MathPapers.Combinatorics.BKWNamedLists

/-! Run the same total-colouring program on the strengthened rectangular
edge budgets. Its output uses the actual lists, including repeated labels. -/
namespace MathPapers.Combinatorics.CGMNProfileSearch
open Finset BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWTrimRows BKWColorLabels
open CompleteTotalLists CGMNColumnSelection
variable {a t : ℕ} {C : Type*} [DecidableEq C]

def usable (a t : ℕ) (E : Input (a*t) C) (i : Fin a) : Finset (Fin t) :=
  univ.filter (fun j => t+1≤(E.get (edge i j)).toFinset.card)

theorem trimmed (E : Input (a*t) C) : usable a t (table (t+1) E)=usable a t E := by
  funext i
  ext j
  simp only [usable,mem_filter,mem_univ,true_and,BKWTrimRows.read,kept,le_min_iff,le_refl,true_and]

theorem encoded (E : Input (a*t) C) (S : List C) (sub : support E ⊆ S) :
    usable a t (encode S E)=usable a t E := by
  funext i
  ext j
  simp only [usable,mem_filter,mem_univ,true_and,cardinal S E sub]

theorem natural (ht : a<t) (V : Input (a+t) ℕ) (E : Input (a*t) ℕ)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (h : ∀ k : Fin a,k.val+1≤(eligible (usable a t E) k).card) :
    ∃ z,(BKWTrimSearch.execute (graph a t) (t+2) (t+1) V E).answer=some z ∧ totalLegal (graph a t) V E z := by
  apply BKWTrimSearch.complete
  apply to_totalLegal
  apply Classical.choice
  apply CGMNShortRows.rectangle a t ht
  · intro i
    exact room _ _ le_rfl (hl i)
  · intro j
    exact room _ _ (by omega) (hr j)
  · intro i j
    exact room _ _ (by omega) (he (edge i j))
  · change ∀ k : Fin a,k.val+1≤(eligible (usable a t (table (t+1) E)) k).card
    rwa [trimmed]

theorem arbitrary (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (h : ∀ k : Fin a,k.val+1≤(eligible (usable a t E) k).card) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z := by
  let V' := table (t+2) V
  let E' := table (t+1) E
  let S := support V' ++ support E'
  have vl : support V' ⊆ S := fun _ h => List.mem_append_left _ h
  have el : support E' ⊆ S := fun _ h => List.mem_append_right _ h
  have h' : ∃ w,(BKWTrimSearch.execute (graph a t) (t+2) (t+1) (encode S V') (encode S E')).answer=some w ∧
      totalLegal (graph a t) (encode S V') (encode S E') w := by
    apply natural ht
    · intro i
      rw [cardinal S V' vl]
      exact room _ _ le_rfl (hl i)
    · intro j
      rw [cardinal S V' vl]
      exact room _ _ (by omega) (hr j)
    · intro e
      rw [cardinal S E' el]
      exact room _ _ (by omega) (he e)
    · rw [encoded _ S el,show usable a t E'=usable a t E from trimmed E]
      exact h
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.succeeds (graph a t)
    (fun U F => (BKWTrimSearch.execute (graph a t) (t+2) (t+1) U F).answer) V' E' h'
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem one_short (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card) (short : ∀ i,(univ \ usable a t E i).card≤1) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z :=
  arbitrary ht V E hl hr he (CGMNShortRows.at_most_one _ ht short)

example : (BKWNamedLists.paint 1 2 (Vector.replicate 3 ["r","b","g","w"])
    (Vector.ofFn fun e => if e.val=0 then ["g","r","r"] else ["w","r","b"])).1.isSome := by decide

end MathPapers.Combinatorics.CGMNProfileSearch
