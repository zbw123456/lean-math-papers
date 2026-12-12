import MathPapers.Combinatorics.CGMNPartialTransfer
import MathPapers.Combinatorics.BKWNamedLists

/-! A colour-type independent solver on any finite endpoint graph for
which a mixed list theorem is known. Its specialization runs on the
partially replaced graph itself. -/
namespace MathPapers.Combinatorics.CGMNPartialColorSearch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWSevenChoice
open BKWTrimRows BKWColorLabels CGMNPartialReplacement
variable {n m b t : ℕ} {C : Type*} [DecidableEq C]

theorem natural (G : Multi n m) (kv ke : ℕ) (known : mixedChoosable G kv ke)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ i,kv≤(V.get i).toFinset.card)
    (he : ∀ e,ke≤(E.get e).toFinset.card) :
    ∃ z,(BKWTrimSearch.execute G kv ke V E).answer=some z ∧ totalLegal G V E z :=
  BKWTrimSearch.complete G kv ke V E (known _ _ (fun i => room _ _ le_rfl (hv i))
    (fun e => room _ _ le_rfl (he e)))

theorem solve (G : Multi n m) (kv ke : ℕ) (known : mixedChoosable G kv ke)
    (V : Input n C) (E : Input m C) (hv : ∀ i,kv≤(V.get i).toFinset.card)
    (he : ∀ e,ke≤(E.get e).toFinset.card) :
    ∃ z,(BKWPaletteCost.solve G kv ke V E).1=some z ∧ totalLegal G V E z := by
  let V' := table kv V
  let E' := table ke E
  let S := support V' ++ support E'
  have vl : support V' ⊆ S := fun _ h => List.mem_append_left _ h
  have el : support E' ⊆ S := fun _ h => List.mem_append_right _ h
  obtain ⟨z,out,ok⟩ := BKWPaletteSolver.succeeds G (fun U F => (BKWTrimSearch.execute G kv ke U F).answer)
    V' E' (natural G kv ke known (encode S V') (encode S E') (fun i => by
      rw [cardinal S V' vl]; exact room _ _ le_rfl (hv i)) (fun e => by
      rw [cardinal S E' el]; exact room _ _ le_rfl (he e)))
  exact ⟨z,(BKWPaletteCost.answer ..).trans out,BKWTrimSearch.lift_legal _ _ _ _ _ ok⟩

theorem on_replacement (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b)) (ht : 3≤t)
    (eligible : CGMNExteriorStars.independent G R ∨ ∃ χ,BKWVertexGraph.twoColor G univ χ)
    (V : Input (Fintype.card (Vertex R t)) C) (E : Input (Fintype.card (Edge R m t)) C)
    (hv : ∀ i,t+2≤(V.get i).toFinset.card) (he : ∀ e,t+2≤(E.get e).toFinset.card) :
    ∃ z,(BKWPaletteCost.solve (graph G s R) (t+2) (t+2) V E).1=some z ∧ totalLegal (graph G s R) V E z := by
  apply solve _ _ _ _ V E hv he
  exact eligible.elim (fun h => CGMNPartialListUpper.total G s R h ht) (fun h => CGMNPartialTransfer.bipartite_upper G s R h (by omega))

theorem work (G : Multi n m) (k : ℕ) (V : Input n C) (E : Input m C) :
    (BKWPaletteCost.solve G k k V E).2≤BKWPaletteCost.parameter (n+m) k+(entries V+entries E)*(k+3) := by
  simpa only [max_self] using BKWPaletteCost.linear_input G k k V E

end MathPapers.Combinatorics.CGMNPartialColorSearch
