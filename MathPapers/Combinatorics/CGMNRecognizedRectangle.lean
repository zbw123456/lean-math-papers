import MathPapers.Combinatorics.CGMNColumnCorrect
import MathPapers.Combinatorics.CGMNProfileSearch

/-! Transport a chosen row order back to the original graph and use an
executable assignment of columns as a sufficient list-size certificate. -/
namespace MathPapers.Combinatorics.CGMNRecognizedRectangle
open Finset CompleteTotalLists CGMNColumnSelection CGMNColumnAlgorithm
open BKWVariableLists BKWTotalColoring BKWCompleteBipartite CGMNProfileSearch
variable {a t : ℕ} {C : Type*} [DecidableEq C]

def original (p : Equiv.Perm (Fin a)) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) (w : Coloring (L ∘ p) M (fun i j => N (p i) j)) : Coloring L M N where
  l i := w.l (p.symm i)
  b := w.b
  e i := w.e (p.symm i)
  lm i := by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using w.lm (p.symm i)
  bm := w.bm
  em i j := by simpa only [Equiv.apply_symm_apply] using w.em (p.symm i) j
  across i := w.across (p.symm i)
  atLeft i := w.atLeft (p.symm i)
  atRight i := w.atRight (p.symm i)
  inRow i := w.inRow (p.symm i)
  inColumn j := (w.inColumn j).comp p.symm.injective

theorem reordered (ht : a<t) (p : Equiv.Perm (Fin a)) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) (hl : ∀ i,t+2≤(L i).card) (hm : ∀ j,t≤(M j).card)
    (he : ∀ i j,t≤(N i j).card)
    (found : (scan (fun i => long N (p i)) a le_rfl).1.isSome=true) : Nonempty (Coloring L M N) := by
  obtain ⟨w⟩ := CGMNShortRows.rectangle a t ht (L ∘ p) M (fun i j => N (p i) j)
    (fun i => hl (p i)) hm (fun i j => he (p i) j) ((CGMNColumnCorrect.decision _).1 found)
  exact ⟨original p L M N w⟩

theorem recognized (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2≤(V.get (left t i)).toFinset.card) (hr : ∀ j,t≤(V.get (right a j)).toFinset.card)
    (he : ∀ e,t≤(E.get e).toFinset.card)
    (found : (scan (usable a t E) a le_rfl).1.isSome=true) :
    ∃ z,(BKWNamedLists.paint a t V E).1=some z ∧ totalLegal (graph a t) V E z :=
  arbitrary ht V E hl hr he ((CGMNColumnCorrect.decision _).1 found)

theorem measured (G : Fin a → Finset (Fin t)) :
    (scan G a le_rfl).2≤a*(t*(2*a+1)) := CGMNColumnCorrect.time G a le_rfl

end MathPapers.Combinatorics.CGMNRecognizedRectangle
