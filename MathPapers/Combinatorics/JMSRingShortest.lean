import MathPapers.Combinatorics.BKWCrownBundle
import Mathlib.Algebra.Group.Fin.Basic

/-! A least cycle in the simple support, with explicit cyclic indices. -/
namespace MathPapers.Combinatorics.JMSRingShortest
open Finset BKWCut BKWVertexGraph BKWCoreSets
variable {n m k : ℕ}

abbrev Circ (k : ℕ) := Fin (k+3)

def Cycle (G : Multi n m) (v : Circ k → Fin n) :=
  Function.Injective v ∧ ∀ i, linked G (v i) (v (i+1))

def Shortest (G : Multi n m) (v : Circ k → Fin n) :=
  Cycle G v ∧ ∀ j, ∀ w : Circ j → Fin n, Cycle G w → k ≤ j

theorem make (G : Multi n m) (p : ℕ → Fin n)
    (inj : Set.InjOn p {i | i < k+3})
    (next : ∀ i, i+1 < k+3 → linked G (p i) (p (i+1)))
    (close : linked G (p (k+2)) (p 0)) :
    Cycle G (fun i : Circ k => p i.val) := by
  refine ⟨fun i j h => Fin.ext (inj i.isLt j.isLt h),fun i => ?_⟩
  dsimp only
  rw [Fin.val_add_one]
  split
  next h => subst i; exact close
  next h =>
    have : i.val ≠ k+2 := fun eq => h (Fin.ext eq)
    exact next i.val (by omega)

theorem exists_cycle (G : Multi n m) (vertices : 0 < n) (two : minTwo G univ) :
    ∃ k, ∃ v : Circ k → Fin n, Cycle G v := by
  have notForest : ¬ BKWForestLeaves.IsForest G := by
    intro forest
    obtain ⟨x,hx,low⟩ := BKWForestLeaves.exists_leaf G forest univ ⟨⟨0,vertices⟩,mem_univ _⟩
    have := two x hx
    omega
  unfold BKWForestLeaves.IsForest SimpleGraph.IsAcyclic at notForest
  push_neg at notForest
  obtain ⟨x,p,cyc⟩ := notForest
  have len := cyc.three_le_length
  obtain ⟨k,eq⟩ : ∃ k, p.length = k+3 := ⟨p.length-3,by omega⟩
  refine ⟨k,_,make G p.getVert ?_ ?_ ?_⟩
  · intro i hi j hj same
    change i < k+3 at hi
    change j < k+3 at hj
    exact cyc.getVert_injOn' (by simp; omega) (by simp; omega) same
  · intro i hi
    exact (BKWForestLeaves.row_adj_iff ..).mp (p.adj_getVert_succ (by omega))
  · have link := (BKWForestLeaves.row_adj_iff ..).mp (p.adj_getVert_succ (i := k+2) (by omega))
    rw [show k+2+1 = p.length by omega,p.getVert_length] at link
    rw [p.getVert_zero]
    exact link

theorem shortest (G : Multi n m) (vertices : 0 < n) (two : minTwo G univ) :
    ∃ k, ∃ v : Circ k → Fin n, Shortest G v := by
  let S := {k | ∃ v : Circ k → Fin n, Cycle G v}
  have best : sInf S ∈ S := Nat.sInf_mem (exists_cycle G vertices two)
  obtain ⟨v,h⟩ := best
  exact ⟨_,v,h,fun j w hw => Nat.sInf_le (show j ∈ S from ⟨w,hw⟩)⟩

end MathPapers.Combinatorics.JMSRingShortest
