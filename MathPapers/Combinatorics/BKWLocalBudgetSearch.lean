import MathPapers.Combinatorics.BKWNamedLists

/-! Local vertex and edge budgets can vary within a single graph.
The search trims only to universal caps, then renames and recovers
the retained colours. -/
namespace MathPapers.Combinatorics.BKWLocalBudgetSearch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWTrimRows BKWColorLabels
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def fits (d : Fin n → ℕ) (V : Input n C) := ∀ i,d i≤(V.get i).toFinset.card

def choice (G : Multi n m) (dv : Fin n → ℕ) (de : Fin m → ℕ) :=
  ∀ (V : Input n ℕ) (E : Input m ℕ),fits dv V → fits de E → ∃ z,totalLegal G V E z

theorem kept {d : Fin n → ℕ} (V : Input n C) (k) (cap : ∀ i,d i≤k) (enough : fits d V) :
    fits d (table k V) := fun i => room _ _ (cap i) (enough i)

theorem encoded {d : Fin n → ℕ} (V : Input n C) (S : List C) (sub : support V ⊆ S) (large : fits d V) :
    fits d (encode S V) := fun i => (cardinal S V sub i).symm ▸ large i

theorem natural (G : Multi n m) {dv de kv ke} (known : choice G dv de) (vc : ∀ i,dv i≤kv) (ec : ∀ e,de e≤ke)
    (V : Input n ℕ) (E : Input m ℕ) (hv : fits dv V) (he : fits de E) :
    ∃ z,(BKWTrimSearch.execute G kv ke V E).answer=some z ∧ totalLegal G V E z :=
  BKWTrimSearch.complete G kv ke V E (known _ _ (kept V kv vc hv) (kept E ke ec he))

theorem solve (G : Multi n m) {dv de kv ke} (known : choice G dv de) (vc : ∀ i,dv i≤kv) (ec : ∀ e,de e≤ke)
    (V : Input n C) (E : Input m C) (hv : fits dv V) (he : fits de E) :
    ∃ z,(BKWPaletteCost.solve G kv ke V E).1=some z ∧ totalLegal G V E z := by
  let V' := table kv V
  let E' := table ke E
  let S := support V' ++ support E'
  have vl : support V' ⊆ S := fun _ h => List.mem_append_left _ h
  have el : support E' ⊆ S := fun _ h => List.mem_append_right _ h
  obtain ⟨z,out,ok⟩ := BKWPaletteSolver.succeeds G (fun U F => (BKWTrimSearch.execute G kv ke U F).answer)
    V' E' (natural G known vc ec _ _ (encoded V' S vl (kept V kv vc hv)) (encoded E' S el (kept E ke ec he)))
  exact ⟨z,(BKWPaletteCost.answer ..).trans out,BKWTrimSearch.lift_legal _ _ _ _ _ ok⟩

end MathPapers.Combinatorics.BKWLocalBudgetSearch
