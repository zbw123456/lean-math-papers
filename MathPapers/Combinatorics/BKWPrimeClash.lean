import MathPapers.Combinatorics.BKWPrimeCells

/-! Every pair that must differ for total colouring occurs in an explicit
translated star or in the cross-shore vertex factors. -/
namespace MathPapers.Combinatorics.BKWPrimeClash

open Finset MvPolynomial BKWPrimeNorm BKWPrimeCells
open scoped BigOperators

variable {n : ℕ}

def Directed (u v : Object n) : Prop := ∃ k : Index n,
  (∃ i j : Fin (n+2), i < j ∧ shift k (rowNodes n j) = u ∧ shift k (rowNodes n i) = v) ∨
  (∃ i j : Fin (n+2), i < j ∧ shift k (colNodes n j) = u ∧ shift k (colNodes n i) = v) ∨
  (∃ j : Index n, shift k (rightNode j) = u ∧ shift k (leftNode 0) = v)

def Clash (u v : Object n) : Prop := Directed u v ∨ Directed v u

theorem shifted_slots :
    (∀ i : Index n, shift i (rowNodes n 0) = leftNode i ∧ shift i (colNodes n 0) = rightNode i) ∧
    (∀ i j : Index n, shift i (rowNodes n (j-i).succ) = edgeNode i j ∧ shift j (colNodes n (i-j).succ) = edgeNode i j) ∧
    ∀ i j : Index n, shift i (rightNode (j-i)) = rightNode j ∧ shift i (leftNode 0) = leftNode i := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> constructor <;> simp [rowNodes,colNodes,rightNode,leftNode,edgeNode,shift,plus]

theorem row_pair (k : Index n) (a b : Fin (n+2)) (ne : a ≠ b) : Clash (shift k (rowNodes n a)) (shift k (rowNodes n b)) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr ⟨k,Or.inl ⟨a,b,lt,rfl,rfl⟩⟩
  · exact Or.inl ⟨k,Or.inl ⟨b,a,gt,rfl,rfl⟩⟩

theorem col_pair (k : Index n) (a b : Fin (n+2)) (ne : a ≠ b) : Clash (shift k (colNodes n a)) (shift k (colNodes n b)) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr ⟨k,Or.inr (Or.inl ⟨a,b,lt,rfl,rfl⟩)⟩
  · exact Or.inl ⟨k,Or.inr (Or.inl ⟨b,a,gt,rfl,rfl⟩)⟩

theorem all_conflicts :
    (∀ i j : Index n, Clash (leftNode i) (rightNode j)) ∧
    (∀ i j : Index n, Clash (edgeNode i j) (leftNode i) ∧ Clash (edgeNode i j) (rightNode j)) ∧
    (∀ i j k : Index n, j ≠ k → Clash (edgeNode i j) (edgeNode i k) ∧ Clash (edgeNode j i) (edgeNode k i)) := by
  refine ⟨fun i j => Or.inr ⟨i,Or.inr (Or.inr ⟨j-i,(shifted_slots.2.2 i j).1,(shifted_slots.2.2 i j).2⟩)⟩,?_,?_⟩
  · intro i j
    constructor
    · rw [←(shifted_slots.2.1 i j).1,←(shifted_slots.1 i).1]
      exact row_pair _ _ _ (Fin.succ_ne_zero _)
    · rw [←(shifted_slots.2.1 i j).2,←(shifted_slots.1 j).2]
      exact col_pair _ _ _ (Fin.succ_ne_zero _)
  · intro i j k ne
    have neq : (j-i).succ ≠ (k-i).succ := fun eq => ne (sub_left_inj.mp (Fin.succ_injective _ eq))
    constructor
    · rw [←(shifted_slots.2.1 i j).1,←(shifted_slots.2.1 i k).1]
      exact row_pair _ _ _ neq
    · rw [←(shifted_slots.2.1 j i).2,←(shifted_slots.2.1 k i).2]
      exact col_pair _ _ _ neq

theorem separate (x : Object n → ℤ) (nz : eval x (polynomial n) ≠ 0) {u v : Object n} (h : Clash u v) :
    x u ≠ x v := by
  have each (k) : eval (x ∘ shift k) (block n) ≠ 0 := by
    rw [polynomial,norm,map_prod] at nz
    simpa [eval_rename] using prod_ne_zero_iff.mp nz k (mem_univ k)
  have directed (u v : Object n) (h : Directed u v) : x u ≠ x v := by
    obtain ⟨k,h⟩ := h
    let y := x ∘ shift k
    have ne := each k
    rw [block,map_mul,map_mul] at ne
    obtain ⟨both,cross⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨rr,cc⟩ := mul_ne_zero_iff.mp both
    have pair (v : Fin (n+2) → Object n) (hc : eval y (star v) ≠ 0) (i j : Fin (n+2)) (lt : i < j) : y (v j) ≠ y (v i) := by
      simp only [BKWPrimeCells.star,map_prod,map_sub,eval_X] at hc
      exact sub_ne_zero.mp (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hc i (mem_univ i)) j (mem_Ioi.mpr lt))
    rcases h with ⟨i,j,h,rfl,rfl⟩ | ⟨i,j,h,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · exact pair _ rr i j h
    · exact pair _ cc i j h
    · simp only [map_prod,map_sub,eval_X] at cross
      exact sub_ne_zero.mp (prod_ne_zero_iff.mp cross j (mem_univ j))
  exact h.elim (directed u v) (fun h => (directed v u h).symm)

end MathPapers.Combinatorics.BKWPrimeClash
