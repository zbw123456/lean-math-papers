import MathPapers.Combinatorics.BKWSupportLists

/-! Any multiplicities on an even cycle. Its two alternating matchings
are represented by the identity and a permutation between equal shores.
Rows may be reversed, repeated or omitted. -/
namespace MathPapers.Combinatorics.BKWEvenMulticircuit

open Finset BKWCut BKWVertexGraph BKWCompleteBipartite BKWShannon
variable {n m : ℕ}

def Ends (σ : Equiv.Perm (Fin n)) (x y : Fin (n+n)) := ∃ i j : Fin n,
  (j = i ∨ j = σ i) ∧ ((x = left n i ∧ y = right n j) ∨ (y = left n i ∧ x = right n j))

theorem ends_swap {σ : Equiv.Perm (Fin n)} {x y} (h : Ends σ x y) : Ends σ y x := by
  obtain ⟨i,j,near,h⟩ := h
  exact ⟨i,j,near,h.symm⟩

theorem ends_linked (G : Multi (n+n) m) (σ : Equiv.Perm (Fin n))
    (rows : ∀ e, Ends σ (G.first.get e) (G.second.get e)) {x y} (adj : linked G x y) : Ends σ x y := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := adj
  · exact rows e
  · exact ends_swap (rows e)

def candidates (σ : Equiv.Perm (Fin n)) : Fin (n+n) → Finset (Fin (n+n)) :=
  Fin.addCases (fun i => {right n i, right n (σ i)}) (fun j => {left n j,left n (σ.symm j)})

theorem at_left (σ : Equiv.Perm (Fin n)) (i) :
    candidates σ (left n i) = {right n i,right n (σ i)} := by simp [candidates,left]

theorem at_right (σ : Equiv.Perm (Fin n)) (j) :
    candidates σ (right n j) = {left n j,left n (σ.symm j)} := by simp only [candidates,right,Fin.addCases_right]

theorem candidate (σ : Equiv.Perm (Fin n)) {x y} (h : Ends σ x y) : y ∈ candidates σ x := by
  obtain ⟨i,j,pair,cross⟩ := h
  rcases cross with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases pair with rfl | rfl <;>
    simp [at_left,at_right]

theorem at_most_two (G : Multi (n+n) m) (σ : Equiv.Perm (Fin n))
    (rows : ∀ e, Ends σ (G.first.get e) (G.second.get e)) (x) : (nbr G univ x).card ≤ 2 := by
  have within : nbr G univ x ⊆ candidates σ x :=
    fun y hy => candidate σ (ends_linked G σ rows (mem_filter.mp hy).2)
  apply (card_le_card within).trans
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · change (candidates σ (left n i)).card ≤ 2
    rw [at_left]
    exact Finset.card_le_two
  · change (candidates σ (right n j)).card ≤ 2
    rw [at_right]
    exact Finset.card_le_two

theorem two_shores (G : Multi (n+n) m) (σ : Equiv.Perm (Fin n))
    (rows : ∀ e, Ends σ (G.first.get e) (G.second.get e)) : ∃ s, twoColor G univ s := by
  obtain ⟨s,hs⟩ := BKWCompleteBipartite.bipartite n n
  refine ⟨s, fun x hx y hy adj => hs x hx y hy ?_⟩
  obtain ⟨i,j,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := ends_linked G σ rows adj
  · exact cross_linked i j
  · exact swap _ (cross_linked i j)

theorem even_multicircuit (G : Multi (n+n) m) (σ : Equiv.Perm (Fin n))
    (rows : ∀ e, Ends σ (G.first.get e) (G.second.get e)) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G + 2) (maxDegree G) :=
  BKWSupportLists.two_neighbours G (two_shores G σ rows) (at_most_two G σ rows)

end MathPapers.Combinatorics.BKWEvenMulticircuit
