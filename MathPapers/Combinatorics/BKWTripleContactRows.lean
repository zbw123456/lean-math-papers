import MathPapers.Combinatorics.BKWTripleContactCross

namespace MathPapers.Combinatorics.BKWTripleContactRows
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap
open BKWTripleContactCross

theorem row_ids (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card) (bad : blocks X R A B C)
    (b u c v) (ba : b∈A) (ca : c∈A) (bb : b∈B) (mu : u∈B) (cc : c∈C) (mv : v∈C)
    (ub : u≠b) (vc : v≠c) (dj : Disjoint B C) :
    ∃ i j k, X={x,i,j,k} ∧ R i={b,c} ∧ R j={u,c} ∧ R k={b,v} ∧ j≠x ∧ k≠x ∧ j≠k := by
  obtain ⟨i,hi,ri⟩ := forced X R A B C x room large bad b ba bb c cc
  obtain ⟨j,hj,rj⟩ := forced X R A C B x room large
    (BKWTripleContactSlots.reverse _ _ _ _ _ bad) c ca cc u mu
  rw [pair_comm] at rj
  obtain ⟨k,hk,rk⟩ := forced X R A B C x room large bad b ba bb v mv
  have uc : u≠c := fun e => disjoint_left.mp dj (e ▸ mu) cc
  have uv : u≠v := fun e => disjoint_left.mp dj (e ▸ mu) mv
  have vb : v≠b := fun e => disjoint_left.mp dj bb (e ▸ mv)
  have ij : i≠j := by
    rintro rfl
    have mem : u∈R i := by simp [rj]
    simp [ri,ub,uc] at mem
  have ik : i≠k := by
    rintro rfl
    have mem : v∈R i := by simp [rk]
    simp [ri,vc,vb] at mem
  have jk : j≠k := by
    rintro rfl
    have mem : u∈R j := by simp [rj]
    simp [rk,ub,uv] at mem
  obtain ⟨ix,mi⟩ := mem_erase.mp hi
  obtain ⟨jx,mj⟩ := mem_erase.mp hj
  obtain ⟨kx,mk⟩ := mem_erase.mp hk
  refine ⟨i,j,k,?_,ri,rj,rk,jx,kx,jk⟩
  have sub : ({x,i,j,k} : Nodes n)⊆X := by simp [insert_subset_iff,hx,mi,mj,mk]
  exact (eq_of_subset_of_card_le sub (by simp [size,ix.symm,jx.symm,kx.symm,ij,ik,jk])).symm

theorem special (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x i j k)
    (large : 3≤(R x).card) (bad : blocks X R A B C)
    (a b u c v) (ma : a∈A) (mu : u∈B) (mv : v∈C)
    (ab : a≠b) (ac : a≠c) (ub : u≠b) (vc : v≠c) (uc : u≠c) (vb : v≠b)
    (eq : X={x,i,j,k}) (ri : R i={b,c}) (rj : R j={u,c}) (rk : R k={b,v}) :
    R x={a,u,v} ∧ a≠u ∧ a≠v ∧ u≠v := by
  obtain ⟨w,hw,p⟩ := bad a ma u mu v mv
  rw [eq] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with e|e|e|e
  · subst w; exact tri _ large _ _ _ p
  · subst w
    have mem := p (show b∈R i by simp [ri])
    simp [ab.symm,ub.symm,vb.symm] at mem
  · subst w
    have mem := p (show c∈R j by simp [rj])
    simp [ac.symm,uc.symm,vc.symm] at mem
  · subst w
    have mem := p (show b∈R k by simp [rk])
    simp [ab.symm,ub.symm,vb.symm] at mem

end MathPapers.Combinatorics.BKWTripleContactRows
