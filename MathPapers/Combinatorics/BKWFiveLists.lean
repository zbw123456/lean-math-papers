import MathPapers.Combinatorics.BKWFiveGraph
import MathPapers.Combinatorics.CompleteTotalLists
import MathPapers.Combinatorics.BKWTheoremCCounterexamples

/-! A nonzero integer graph coefficient gives arbitrary per-object lists,
including five colours on the diagonal matching of K₅,₅. -/
namespace MathPapers.Combinatorics.BKWFiveLists

open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph CompleteTotalLists
open scoped BigOperators

def slots {C : Type*} (L M : I → C) (N : I → I → C) (v : Cell) : C :=
  ![L v.1,M v.1,N v.1 v.1,N v.1 (v.1+1),N v.1 (v.1+2),N v.1 (v.1+3),N v.1 (v.1+4)] v.2

theorem at_left {C : Type*} (L M : I → C) (N : I → I → C) (i : I) : slots L M N (left i) = L i := rfl
theorem at_right {C : Type*} (L M : I → C) (N : I → I → C) (j : I) : slots L M N (right j) = M j := rfl
theorem at_edge {C : Type*} (L M : I → C) (N : I → I → C) (i j : I) : slots L M N (edge i j) = N i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem cell_cases (v : Cell) :
    (∃ i, v = left i) ∨ (∃ j, v = right j) ∨ (∃ i j, v = edge i j) :=
  (by decide : ∀ w : Cell, (∃ i, w = left i) ∨ (∃ j, w = right j) ∨ (∃ i j, w = edge i j)) v

theorem exponent_profile :
    (∀ i, degreeAt (left i).2 = 5) ∧ (∀ j, degreeAt (right j).2 = 6) ∧
    ∀ i j, degreeAt (edge i j).2 + 1 = if i=j then 5 else 6 := by decide

theorem local_lists (coefficient : BKWFiveGraph.polynomial.coeff (lift target) ≠ 0)
    (L M : I → Finset ℕ) (N : I → I → Finset ℕ)
    (hl : ∀ i, 6 ≤ (L i).card) (hr : ∀ j, 7 ≤ (M j).card) (he : ∀ i j, (if i=j then 5 else 6) ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  let S := slots L M N
  let A (v : Cell) := (S v).image Int.ofNat
  have large (v : Cell) : lift target v < (A v).card := by
    change lift target v < ((S v).image Int.ofNat).card
    rw [card_image_of_injective _ Int.ofNat_injective,lift_apply,target_apply]
    rcases cell_cases v with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩
    · rw [exponent_profile.1]
      exact hl i
    · rw [exponent_profile.2.1]
      exact hr j
    · change degreeAt (edge i j).2+1 ≤ (slots L M N (edge i j)).card
      rw [at_edge,exponent_profile.2.2]
      exact he i j
  have exactDegree := le_antisymm (target_degree ▸ degree_bound : BKWFiveGraph.polynomial.totalDegree ≤ (lift target).degree)
    (le_totalDegree (mem_support_iff.mpr coefficient))
  obtain ⟨x,mem,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ coefficient exactDegree A large
  let c (v : Cell) := (x v).toNat
  have valid (v : Cell) : c v ∈ S v ∧ ((c v : ℕ) : ℤ) = x v := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem v)
    dsimp [c]; rw [←eq]; exact ⟨hz,rfl⟩
  have sep {a b : Cell} (h : Clash a b) : c a ≠ c b := by
    intro eq
    exact separate x nz h ((valid a).2.symm.trans ((congrArg Int.ofNat eq).trans (valid b).2))
  refine ⟨⟨fun i => c (left i),fun j => c (right j),fun i j => c (edge i j),
    fun i => (valid _).1,fun j => (valid _).1,fun i j => at_edge L M N i j ▸ (valid (edge i j)).1,
    fun i j => sep (all_conflicts.1 i j),fun i j => sep (all_conflicts.2.1 i j).1,
    fun i j => sep (all_conflicts.2.1 i j).2,?_,?_⟩⟩
  · intro i j k eq
    exact Classical.byContradiction (fun h => sep (all_conflicts.2.2 i j k h).1 eq)
  · intro j i k eq
    exact Classical.byContradiction (fun h => sep (all_conflicts.2.2 j i k h).2 eq)

end MathPapers.Combinatorics.BKWFiveLists
