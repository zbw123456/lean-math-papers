import MathPapers.Combinatorics.BKWPrimeSquare
import MathPapers.Combinatorics.BKWMatchingTables

/-! At any prime order, one may save a colour at every edge of any partial
matching and choose which shore receives the smaller vertex lists. -/
namespace MathPapers.Combinatorics.BKWPrimeMatchingLists

open BKWMatchingExtension BKWMatchingBudget CompleteTotalLists BKWMatchingTables
open BKWVariableLists BKWCompleteBipartite BKWTotalColoring

theorem prescribed {p : ℕ} (hp : p.Prime) (M : Finset (Pair p)) (hm : Matching M)
    (L R : Fin p → Finset ℕ) (E : Fin p → Fin p → Finset ℕ)
    (shores : ((∀ i, p+1≤(L i).card) ∧ (∀ j, p+2≤(R j).card)) ∨
      ((∀ i, p+2≤(L i).card) ∧ (∀ j, p+1≤(R j).card)))
    (budget : ∀ i j, (if (i,j)∈M then p else p+1)≤(E i j).card) :
    Nonempty (Coloring L R E) :=
  either_shore (BKWPrimeSquare.matching_lists hp) M hm L R E shores budget

theorem actual {p : ℕ} (hp : p.Prime) (L R : Fin p → Finset ℕ) (E : Fin p → Fin p → Finset ℕ)
    (shores : ((∀ i, p+1≤(L i).card) ∧ (∀ j, p+2≤(R j).card)) ∨
      ((∀ i, p+2≤(L i).card) ∧ (∀ j, p+1≤(R j).card)))
    (floor : ∀ i j, p≤(E i j).card) (hm : Matching (deficits E)) :
    Nonempty (Coloring L R E) :=
  from_actual_sizes (BKWPrimeSquare.matching_lists hp) L R E shores floor hm

theorem endpoint_tables {p : ℕ} (hp : p.Prime) (V : Input (p+p) ℕ) (E : Input (p*p) ℕ)
    (shores : ((∀ i, p+1≤(V.get (left p i)).toFinset.card) ∧ (∀ j, p+2≤(V.get (right p j)).toFinset.card)) ∨
      ((∀ i, p+2≤(V.get (left p i)).toFinset.card) ∧ (∀ j, p+1≤(V.get (right p j)).toFinset.card)))
    (floor : ∀ i j, p≤(E.get (edge i j)).toFinset.card)
    (hm : Matching (deficits (fun i j => (E.get (edge i j)).toFinset))) :
    ∃ z, totalLegal (graph p p) V E z := by
  obtain ⟨c⟩ := actual hp _ _ _ shores floor hm
  exact to_totalLegal V E c

end MathPapers.Combinatorics.BKWPrimeMatchingLists
