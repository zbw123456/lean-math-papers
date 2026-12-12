import MathPapers.Combinatorics.BKWHubsBoundary

/-! The half-degree obstruction is to extension only. The very same
lists admit a legal total colouring when the prescriptions are removed. -/
namespace MathPapers.Combinatorics.BKWHubsSharp
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWHubsBalance BKWHubsLight BKWHubsVertices BKWBouquetBalance BKWHubs BKWHubsBoundary

theorem support (k : ℕ) (x) : (nbr (graph k) univ x).card≤2 := by
  have sub : nbr (graph k) univ x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun eq => no_self (graph k) x (eq ▸ (mem_filter.mp hy).2),mem_univ _⟩
  exact (card_le_card sub).trans (by simp)

theorem freely (k : ℕ) : ∃ t, totalLegal (graph k) (vertices k) (edges k) t := by
  obtain ⟨hv,_,he⟩ := budgets k
  exact BKWSupportLists.two_neighbours (graph k) ⟨side,bipartite k⟩ (support k)
    (vertices k) (edges k) (fun x => (hv x).ge) (fun e => (Nat.le_succ _).trans (he e).1.ge)

theorem sharp (k : ℕ) (pos : 0<k) :
    mono side false tips ∧ shape (graph k) tips ∧ ¬clear (graph k) tips ∧
    (∀ z∈tips, ∀ y, linked (graph k) y z → 2 * mult (graph k) y z=maxDegree (graph k)) ∧
    (∃ t, totalLegal (graph k) (vertices k) (edges k) t) ∧
    ¬ ∃ t, totalLegal (graph k) (vertices k) (edges k) t ∧ ∀ z∈tips, t.1.get z=prescribed k z := by
  have same : mono side false tips := by unfold mono; decide
  have bound : shape (graph k) tips := fun x _ => .inl (support k x)
  refine ⟨same,bound,?_,limit k,freely k,impossible k pos⟩
  intro ok
  obtain ⟨hv,hc,he⟩ := budgets k
  obtain ⟨t,_,legal,fix⟩ := solve_correct (graph k) side (bipartite k) false tips same bound ok
    (prescribed k) (vertices k) (edges k) hc (fun x _ => (hv x).ge)
    (fun e => ((he e).2.trans (he e).1.symm).le)
  exact impossible k pos ⟨t,legal,fix⟩

end MathPapers.Combinatorics.BKWHubsSharp
