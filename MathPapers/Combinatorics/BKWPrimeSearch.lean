import MathPapers.Combinatorics.BKWTrimSearch
import MathPapers.Combinatorics.BKWPrimeMatchingLists

/-! Return a colouring of an actual prime square and bound the charged
cost by an explicit function of p plus a linear input-scanning term. -/
namespace MathPapers.Combinatorics.BKWPrimeSearch
open Finset BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWTrimRows
open BKWMatchingExtension BKWMatchingBudget
variable {p : ℕ}

def findColoring (p : ℕ) (V : Input (p+p) ℕ) (E : Input (p*p) ℕ) := BKWTrimSearch.execute (graph p p) (p+2) (p+1) V E

theorem same_matching (p : ℕ) (E : Input (p*p) ℕ) :
    deficits (fun i j => ((table (p+1) E).get (edge i j)).toFinset) = deficits (fun i j => (E.get (edge i j)).toFinset) := by
  ext ij
  simp only [deficits,mem_filter,mem_univ,true_and,BKWTrimRows.read,kept]
  omega

theorem matching_correct (hp : p.Prime) (V : Input (p+p) ℕ) (E : Input (p*p) ℕ)
    (shores : ((∀ i,p+1≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+2≤(V.get (right p j)).toFinset.card)) ∨
      ((∀ i,p+2≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+1≤(V.get (right p j)).toFinset.card)))
    (floor : ∀ i j,p≤(E.get (edge i j)).toFinset.card) (hm : Matching (deficits (fun i j => (E.get (edge i j)).toFinset))) :
    ∃ z,(findColoring p V E).answer=some z ∧ totalLegal (graph p p) V E z := by
  apply BKWTrimSearch.complete
  apply BKWPrimeMatchingLists.endpoint_tables hp
  · rcases shores with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Or.inl ⟨fun i => room _ _ (by omega) (hl i),fun j => room _ _ le_rfl (hr j)⟩
    · exact Or.inr ⟨fun i => room _ _ le_rfl (hl i),fun j => room _ _ (by omega) (hr j)⟩
  · exact fun i j => room _ _ (by omega) (floor i j)
  · rwa [same_matching]

theorem uniform_correct (hp : p.Prime) (V : Input (p+p) ℕ) (E : Input (p*p) ℕ)
    (hv : ∀ x,p+2≤(V.get x).toFinset.card) (he : ∀ e,p+1≤(E.get e).toFinset.card) :
    ∃ z,(findColoring p V E).answer=some z ∧ totalLegal (graph p p) V E z := by
  apply BKWTrimSearch.complete
  exact BKWPrimeSquare.conjecture_C_prime_square hp _ _ (fun x => room _ _ le_rfl (hv x)) (fun e => room _ _ le_rfl (he e))

def parameter (p : ℕ) := p+p+p*p+BKWTrimSearch.searchBound (p+p+p*p) (p+2)

theorem linear_input (p : ℕ) (V : Input (p+p) ℕ) (E : Input (p*p) ℕ) :
    (findColoring p V E).cost ≤ parameter p + (entries V+entries E)*(p+5) := by
  have work := BKWTrimSearch.time (graph p p) (p+2) (p+1) V E
  rw [max_eq_left (show p+1≤p+2 by omega)] at work
  unfold findColoring parameter
  apply work.trans
  have edge := Nat.mul_le_mul_left (entries E) (show (p+1)+3≤p+5 by omega)
  rw [Nat.add_mul,show p+2+3=p+5 by omega]
  omega

example : (findColoring 2 (Vector.replicate 4 [5,0,1,2,2,2]) (Vector.replicate 4 [7,1,0,0])).answer.isSome := by decide

end MathPapers.Combinatorics.BKWPrimeSearch
