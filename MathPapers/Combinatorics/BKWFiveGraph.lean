import MathPapers.Combinatorics.BKWFiveNorm
import Mathlib.Combinatorics.Nullstellensatz

/-! The 175 oriented total-colouring conflicts of K₅,₅ are grouped by five
simultaneous shifts of the endpoints. Every physical edge is indexed by
its left endpoint and the difference between its two endpoint indices. -/
namespace MathPapers.Combinatorics.BKWFiveGraph

open Finset MvPolynomial BKWFiveFolded BKWFiveNorm BKWFiveOrbit
open scoped BigOperators

def left (i : I) : Cell := (i,0)
def right (j : I) : Cell := (j,1)
def eSlot : I → Slot := ![2,3,4,5,6]
def edge (i j : I) : Cell := (i,eSlot (j-i))

def rowNodes : Fin 6 → Cell := Fin.cons (left 0) (edge 0)
def colNodes : Fin 6 → Cell := Fin.cons (right 0) (fun i => edge i 0)

noncomputable def block {R : Type*} [CommRing R] : MvPolynomial Cell R :=
  clique rowNodes * clique colNodes * ∏ j, (X (right j)-X (left 0))

noncomputable def polynomial : MvPolynomial Cell ℤ := norm block

theorem fold_block : rename Prod.snd (block : MvPolynomial Cell (ZMod 5)) = folded := by
  have re (v : Fin 6 → Cell) : rename Prod.snd (clique (R := ZMod 5) v) = clique (Prod.snd ∘ v) := by
    simp [clique,Function.comp_def]
  have r : Prod.snd ∘ rowNodes = row := by funext i; fin_cases i <;> decide
  have c : Prod.snd ∘ colNodes = col := by funext i; fin_cases i <;> decide
  simp [block,re,r,c,folded,right,left]

theorem reduce_mod_five :
    ((polynomial.coeff (lift target) : ℤ) : ZMod 5) = folded.coeff target := by
  let h := Int.castRingHom (ZMod 5)
  have changeR (v : Fin 6 → Cell) : map h (clique (R := ℤ) v) = clique (R := ZMod 5) v := by
    simp [clique]
  have hb : map h block = (block : MvPolynomial Cell (ZMod 5)) := by simp [block,changeR]
  have hp : map h polynomial = norm (block : MvPolynomial Cell (ZMod 5)) := by
    simp [polynomial,norm,map_rename,hb]
  change h (polynomial.coeff (lift target)) = _
  rw [←coeff_map,hp,coeff_fold,fold_block]

theorem degree_bound : polynomial.totalDegree ≤ 175 := by
  have one (u v : Cell) : ((X u-X v : MvPolynomial Cell ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have cl (v : Fin 6 → Cell) : (clique (R := ℤ) v).totalDegree ≤ 15 := by
    apply (totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑ i : Fin 6, ∑ _j ∈ Ioi i, 1 := sum_le_sum fun i _ =>
        (totalDegree_finset_prod _ _).trans (sum_le_sum fun j _ => one (v j) (v i))
      _ = _ := by decide
  have cross := (totalDegree_finset_prod univ (fun j => (X (right j)-X (left 0) : MvPolynomial Cell ℤ))).trans
    (sum_le_sum fun j _ => one (right j) (left 0))
  have small : (block : MvPolynomial Cell ℤ).totalDegree ≤ 35 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add (cl rowNodes) (cl colNodes)))
      (cross.trans_eq (by decide : (∑ _i : I, (1 : ℕ)) = 5)))
  apply (totalDegree_finset_prod _ _).trans
  exact (sum_le_sum (fun k _ => (totalDegree_rename_le (shift k) block).trans small)).trans_eq (by decide)

theorem target_degree : (lift target).degree = 175 := by
  change (lift target).sum (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [lift_apply,target_apply]
  decide

def Directed (u v : Cell) : Prop := ∃ k : I,
  (∃ i j : Fin 6, i < j ∧ shift k (rowNodes j) = u ∧ shift k (rowNodes i) = v) ∨
  (∃ i j : Fin 6, i < j ∧ shift k (colNodes j) = u ∧ shift k (colNodes i) = v) ∨
  (∃ j : I, shift k (right j) = u ∧ shift k (left 0) = v)

def Clash (u v : Cell) : Prop := Directed u v ∨ Directed v u

theorem shifted_slots :
    (∀ i, shift i (rowNodes 0) = left i ∧ shift i (colNodes 0) = right i) ∧
    (∀ i j, shift i (rowNodes (j-i).succ) = edge i j ∧ shift j (colNodes (i-j).succ) = edge i j) ∧
    ∀ i j, shift i (right (j-i)) = right j ∧ shift i (left 0) = left i := by decide

theorem row_pair (k : I) (a b : Fin 6) (ne : a ≠ b) : Clash (shift k (rowNodes a)) (shift k (rowNodes b)) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr ⟨k,Or.inl ⟨a,b,lt,rfl,rfl⟩⟩
  · exact Or.inl ⟨k,Or.inl ⟨b,a,gt,rfl,rfl⟩⟩

theorem col_pair (k : I) (a b : Fin 6) (ne : a ≠ b) : Clash (shift k (colNodes a)) (shift k (colNodes b)) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr ⟨k,Or.inr (Or.inl ⟨a,b,lt,rfl,rfl⟩)⟩
  · exact Or.inl ⟨k,Or.inr (Or.inl ⟨b,a,gt,rfl,rfl⟩)⟩

theorem all_conflicts :
    (∀ i j, Clash (left i) (right j)) ∧
    (∀ i j, Clash (edge i j) (left i) ∧ Clash (edge i j) (right j)) ∧
    (∀ i j k, j ≠ k → Clash (edge i j) (edge i k) ∧ Clash (edge j i) (edge k i)) := by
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

theorem separate (x : Cell → ℤ) (nz : eval x polynomial ≠ 0) {u v : Cell} (h : Clash u v) :
    x u ≠ x v := by
  have each (k) : eval (x ∘ shift k) block ≠ 0 := by
    rw [polynomial,norm,map_prod] at nz
    simpa [eval_rename] using prod_ne_zero_iff.mp nz k (mem_univ k)
  have directed (u v : Cell) (h : Directed u v) : x u ≠ x v := by
    obtain ⟨k,h⟩ := h
    let y := x ∘ shift k
    have ne := each k
    rw [block,map_mul,map_mul] at ne
    obtain ⟨both,cross⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨rr,cc⟩ := mul_ne_zero_iff.mp both
    have pair (v : Fin 6 → Cell) (hc : eval y (clique v) ≠ 0) (i j : Fin 6) (lt : i < j) : y (v j) ≠ y (v i) := by
      simp only [clique,map_prod,map_sub,eval_X] at hc
      exact sub_ne_zero.mp (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hc i (mem_univ i)) j (mem_Ioi.mpr lt))
    rcases h with ⟨i,j,h,rfl,rfl⟩ | ⟨i,j,h,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · exact pair _ rr i j h
    · exact pair _ cc i j h
    · simp only [map_prod,map_sub,eval_X] at cross
      exact sub_ne_zero.mp (prod_ne_zero_iff.mp cross j (mem_univ j))
  exact h.elim (directed u v) (fun h => (directed v u h).symm)

end MathPapers.Combinatorics.BKWFiveGraph
