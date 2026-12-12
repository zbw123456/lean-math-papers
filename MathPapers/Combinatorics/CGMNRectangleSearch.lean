import MathPapers.Combinatorics.BKWTrimSearch
import MathPapers.Combinatorics.CGMNLemmaEight

/-! Executable search on the lists in Lemma 8 and its padded rectangles.
The charged cost is linear in raw input length at each fixed pair of dimensions. -/
namespace MathPapers.Combinatorics.CGMNRectangleSearch
open Finset BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWTrimRows
open CompleteTotalLists
variable {a t : ℕ}

def findColoring (a t : ℕ) (V : Input (a+t) ℕ) (E : Input (a*t) ℕ) :=
  BKWTrimSearch.execute (graph a t) (t+2) (t+1) V E

theorem rectangle (ha : 1 ≤ a) (hat : a < t) (V : Input (a+t) ℕ) (E : Input (a*t) ℕ)
    (hl : ∀ i,t+2 ≤ (V.get (left t i)).toFinset.card)
    (hr : ∀ j,t ≤ (V.get (right a j)).toFinset.card) (he : ∀ e,t+1 ≤ (E.get e).toFinset.card) :
    ∃ z, (findColoring a t V E).answer = some z ∧ totalLegal (graph a t) V E z := by
  apply BKWTrimSearch.complete
  obtain ⟨w⟩ := CGMNLemmaEight.padded_rectangle ha hat
    (fun i => ((table (t+2) V).get (left t i)).toFinset)
    (fun j => ((table (t+2) V).get (right a j)).toFinset)
    (fun i j => ((table (t+1) E).get (edge i j)).toFinset)
    (fun i => room _ _ le_rfl (hl i)) (fun j => room _ _ (by omega) (hr j))
    (fun i j => room _ _ le_rfl (he (edge i j)))
  exact to_totalLegal _ _ w

theorem lemma_8 (ht : 3 ≤ t) (V : Input (t-1+t) ℕ) (E : Input ((t-1)*t) ℕ)
    (hl : ∀ i,t+2 ≤ (V.get (left t i)).toFinset.card)
    (hr : ∀ j,t ≤ (V.get (right (t-1) j)).toFinset.card) (he : ∀ e,t+1 ≤ (E.get e).toFinset.card) :
    ∃ z, (findColoring (t-1) t V E).answer = some z ∧ totalLegal (graph (t-1) t) V E z :=
  rectangle (by omega) (by omega) V E hl hr he

theorem empty_shore (t : ℕ) (V : Input (0+t) ℕ) (E : Input (0*t) ℕ)
    (hr : ∀ j,1 ≤ (V.get (right 0 j)).toFinset.card) :
    ∃ z, (findColoring 0 t V E).answer = some z ∧ totalLegal (graph 0 t) V E z := by
  apply BKWTrimSearch.complete
  let R := fun j => ((table (t+2) V).get (right 0 j)).toFinset
  have inhabited (j : Fin t) : (R j).Nonempty :=
    card_pos.mp (room _ _ (by omega) (hr j))
  apply to_totalLegal _ _
  refine ⟨Fin.elim0,fun j => (R j).min' (inhabited j),Fin.elim0,?_,fun j => min'_mem _ _,?_,?_,?_,?_,?_,?_⟩
  all_goals first | intro i; exact Fin.elim0 i | intro _ i; exact Fin.elim0 i


def parameter (a t : ℕ) := a+t+a*t+BKWTrimSearch.searchBound (a+t+a*t) (t+2)

theorem linear_input (a t : ℕ) (V : Input (a+t) ℕ) (E : Input (a*t) ℕ) :
    (findColoring a t V E).cost ≤ parameter a t + (entries V+entries E)*(t+5) := by
  have h := BKWTrimSearch.time (graph a t) (t+2) (t+1) V E
  rw [max_eq_left (show t+1≤t+2 by omega)] at h
  unfold findColoring parameter
  apply h.trans
  have edges := Nat.mul_le_mul_left (entries E) (show (t+1)+3≤t+5 by omega)
  rw [Nat.add_mul,show t+2+3=t+5 by omega]
  omega

example : (findColoring 0 2 (Vector.replicate 2 [9,9]) (Vector.replicate 0 [])).answer.isSome := by decide
example : (findColoring 1 2 (Vector.replicate 3 [4,1,2,0]) (Vector.replicate 2 [2,3,1])).answer.isSome := by decide

end MathPapers.Combinatorics.CGMNRectangleSearch
