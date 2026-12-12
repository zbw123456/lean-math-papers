import MathPapers.Combinatorics.BKWPaletteCost

/-! A bounded-width implementation for arbitrary decidable colour types.
The same solver handles a designated matching of shorter prime-square
edge lists and the original nonsquare rectangle budgets. -/
namespace MathPapers.Combinatorics.BKWNamedLists
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWTrimRows
open BKWMatchingExtension
variable {a p t : ℕ} {C : Type*} [DecidableEq C]

def paint (a t : ℕ) (V : Input (a+t) C) (E : Input (a*t) C) :=
  BKWPaletteCost.solve (graph a t) (t+2) (t+1) V E

theorem short_edges (E : Input (p*p) C) :
    BKWPaletteSolver.shortEdges p (table (p+1) E)=BKWPaletteSolver.shortEdges p E := by
  ext ij
  simp only [BKWPaletteSolver.shortEdges,mem_filter,mem_univ,true_and,BKWTrimRows.read,kept]
  omega

theorem matching (hp : p.Prime) (V : Input (p+p) C) (E : Input (p*p) C)
    (shores : ((∀ i,p+1≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+2≤(V.get (right p j)).toFinset.card)) ∨
      ((∀ i,p+2≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+1≤(V.get (right p j)).toFinset.card)))
    (he : ∀ i j,p≤(E.get (edge i j)).toFinset.card) (hm : Matching (BKWPaletteSolver.shortEdges p E)) :
    ∃ z,(paint p p V E).1=some z ∧ totalLegal (graph p p) V E z := by
  have shores' : ((∀ i,p+1≤((table (p+2) V).get (left p i)).toFinset.card) ∧
      (∀ j,p+2≤((table (p+2) V).get (right p j)).toFinset.card)) ∨
      ((∀ i,p+2≤((table (p+2) V).get (left p i)).toFinset.card) ∧ (∀ j,p+1≤((table (p+2) V).get (right p j)).toFinset.card)) := by
    rcases shores with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Or.inl ⟨fun i => room _ _ (by omega) (hl i),fun j => room _ _ le_rfl (hr j)⟩
    · exact Or.inr ⟨fun i => room _ _ le_rfl (hl i),fun j => room _ _ (by omega) (hr j)⟩
  have edge := fun i j => room (k := p+1) E (edge i j) (by omega) (he i j)
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.matching_correct hp _ _ shores' edge ((short_edges E).symm ▸ hm)
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem prime (hp : p.Prime) (V : Input (p+p) C) (E : Input (p*p) C)
    (hv : ∀ x,p+2≤(V.get x).toFinset.card) (he : ∀ e,p+1≤(E.get e).toFinset.card) :
    ∃ z,(paint p p V E).1=some z ∧ totalLegal (graph p p) V E z := by
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.prime_correct hp (table (p+2) V) (table (p+1) E)
    (fun x => room _ _ le_rfl (hv x)) (fun e => room _ _ le_rfl (he e))
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem rectangle (ha : 1≤a) (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t+1≤(E.get e).toFinset.card) : ∃ z,(paint a t V E).1=some z ∧ totalLegal (graph a t) V E z := by
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.rectangle_correct ha ht (table (t+2) V) (table (t+1) E)
    (fun i => room _ _ le_rfl (hl i)) (fun j => room _ _ (by omega) (hr j)) (fun e => room _ _ le_rfl (he e))
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem empty (V : Input (0+t) C) (E : Input (0*t) C) (h : ∀ j,1≤(V.get (right 0 j)).toFinset.card) :
    ∃ z,(paint 0 t V E).1=some z ∧ totalLegal (graph 0 t) V E z := by
  obtain ⟨z,got,good⟩ := BKWPaletteSolver.empty (table (t+2) V) (table (t+1) E)
    (fun j => room _ _ (by omega) (h j))
  exact ⟨z,(BKWPaletteCost.answer ..).trans got,BKWTrimSearch.lift_legal _ _ _ _ _ good⟩

theorem linear_input (a t : ℕ) (V : Input (a+t) C) (E : Input (a*t) C) :
    (paint a t V E).2 ≤ BKWPaletteCost.parameter (a+t+a*t) (t+2)+(entries V+entries E)*(t+5) := by
  simpa only [paint,max_eq_left (show t+1≤t+2 by omega),show t+2+3=t+5 by omega] using
    BKWPaletteCost.linear_input (graph a t) (t+2) (t+1) V E

example : (paint 1 2 (Vector.replicate 3 ["red","teal","black","blue","teal"])
    (Vector.replicate 2 ["teal","blue","black","teal"])).1.isSome := by decide

end MathPapers.Combinatorics.BKWNamedLists
