import MathPapers.Combinatorics.BKWPrimeDegree
import MathPapers.Combinatorics.BKWPrimeClash
import MathPapers.Combinatorics.CompleteTotalLists

/-! Lift arbitrary finite lists to the integer grid, find a nonzero evaluation,
and restrict the values to actual vertices and edges. -/
namespace MathPapers.Combinatorics.BKWPrimeLists

open Finset MvPolynomial BKWPrimeNorm BKWPrimeCells BKWPrimeClash BKWPrimeDegree BKWPrimeFoldedTerms CompleteTotalLists
open scoped BigOperators

variable {n : ℕ}

def slots {C : Type*} (L M : Index n → C) (N : Index n → Index n → C) : Object n → C
  | (i,.inl _) => L i
  | (i,.inr (.inl _)) => M i
  | (i,.inr (.inr (.inl _))) => N i i
  | (i,.inr (.inr (.inr k))) => N i (i+k.succ)

theorem at_edge {C : Type*} (L M : Index n → C) (N : Index n → Index n → C) (i j : Index n) :
    slots L M N (edgeNode i j) = N i j := by
  have at_offset (k : Index n) : slots L M N (i,eSlot k) = N i (i+k) := by
    refine Fin.cases ?_ (fun _ => rfl) k
    simp [eSlot,slots]
  exact (at_offset (j-i)).trans (congrArg (N i) (add_sub_cancel i j))

theorem grid_budget (L M : Index n → Finset ℕ) (N : Index n → Index n → Finset ℕ)
    (hl : ∀ i, n+2 ≤ (L i).card) (hr : ∀ j, n+3 ≤ (M j).card)
    (he : ∀ i j, (if i=j then n+1 else n+2) ≤ (N i j).card) (v : Object n) :
    lift (target n) v < (slots L M N v).card := by
  rcases v with ⟨i,u|u|u|k⟩
  · exact hl i
  · exact hr i
  · simpa only [if_pos rfl] using he i i
  · have ne : i ≠ i+k.succ := by
      intro h
      exact k.succ_ne_zero ((add_right_inj i).mp ((add_zero i).trans h)).symm
    simpa only [if_neg ne] using he i (i+k.succ)

theorem local_lists (coefficient : (polynomial n).coeff (lift (target n)) ≠ 0)
    (L M : Index n → Finset ℕ) (N : Index n → Index n → Finset ℕ)
    (hl : ∀ i, n+2 ≤ (L i).card) (hr : ∀ j, n+3 ≤ (M j).card)
    (he : ∀ i j, (if i=j then n+1 else n+2) ≤ (N i j).card) : Nonempty (Coloring L M N) := by
  let S := slots L M N
  let A (v : Object n) := (S v).image Int.ofNat
  have large (v : Object n) : lift (target n) v < (A v).card := by
    change lift (target n) v < ((S v).image Int.ofNat).card
    rw [card_image_of_injective _ Int.ofNat_injective]
    exact grid_budget L M N hl hr he v
  have exactDegree := le_antisymm ((target_degree n) ▸ degree_bound n : (polynomial n).totalDegree ≤ (lift (target n)).degree)
    (le_totalDegree (mem_support_iff.mpr coefficient))
  obtain ⟨x,mem,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ coefficient exactDegree A large
  let c (v : Object n) := (x v).toNat
  have valid (v : Object n) : c v ∈ S v ∧ ((c v : ℕ) : ℤ) = x v := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem v)
    dsimp [c]; rw [←eq]; exact ⟨hz,rfl⟩
  have sep {a b : Object n} (h : Clash a b) : c a ≠ c b := by
    intro eq
    exact separate x nz h ((valid a).2.symm.trans ((congrArg Int.ofNat eq).trans (valid b).2))
  refine ⟨⟨fun i => c (leftNode i),fun j => c (rightNode j),fun i j => c (edgeNode i j),
    fun i => (valid _).1,fun j => (valid _).1,fun i j => at_edge L M N i j ▸ (valid (edgeNode i j)).1,
    fun i j => sep (all_conflicts.1 i j),fun i j => sep (all_conflicts.2.1 i j).1,
    fun i j => sep (all_conflicts.2.1 i j).2,?_,?_⟩⟩
  · intro i j k eq
    exact Classical.byContradiction (fun h => sep (all_conflicts.2.2 i j k h).1 eq)
  · intro j i k eq
    exact Classical.byContradiction (fun h => sep (all_conflicts.2.2 j i k h).2 eq)

end MathPapers.Combinatorics.BKWPrimeLists
