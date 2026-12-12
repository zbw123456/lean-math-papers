import MathPapers.Combinatorics.BKWTripleContactSlots

namespace MathPapers.Combinatorics.BKWTripleContactOverlap
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots

theorem apart (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (ha : 3≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (bad : blocks X R A B C) : Disjoint B C := by
  refine disjoint_left.mpr ?_
  intro b mb mc
  have act (a) (ma : a∈A) : ∃ i∈X.erase x, R i⊆{a,b} := by
    obtain ⟨i,hi,sub⟩ := bad a ma b mb b mc
    rw [insert_eq_of_mem (mem_singleton_self b)] at sub
    have cap := (card_le_card sub).trans Finset.card_le_two
    exact ⟨i,mem_erase.mpr ⟨fun h => by subst i; omega,hi⟩,sub⟩
  have no : b∉A := by
    intro hit
    obtain ⟨i,_,p⟩ := act b hit
    exact (pair _ (room i) _ _ p).2 rfl
  have all := (slots _ R (fun _ => b) A room act).2 (by rw [card_erase_of_mem hx,size]; omega)
  obtain ⟨u,mu,ub⟩ := twice B hb b
  obtain ⟨v,mv,vb⟩ := twice C hc b
  obtain ⟨k,only⟩ := key _ large u v
  obtain ⟨a,ma,ne⟩ := twice A (by omega) k
  obtain ⟨i,hi,p⟩ := bad a ma u mu v mv
  have ix : i≠x := fun e => by subst i; exact ne (only a p)
  obtain ⟨d,_,q⟩ := all i (mem_erase.mpr ⟨ix,hi⟩)
  have mem := p (show b∈R i by rw [(pair _ (room i) _ _ q).1]; simp)
  have ba : b≠a := fun e => no (e.symm ▸ ma)
  simp [ba,ub.symm,vb.symm] at mem

theorem shared (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (ha : 2≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (bad : blocks X R A B C) (dj : Disjoint B C) :
    (∃ b∈B, b∈A) ∨ ∃ c∈C, c∈A := by
  classical
  by_contra! h
  let u := X.equivFin.trans (finCongr size)
  let L : Fin 3 → Finset ℕ := ![A,B,C]
  let S (i) := R (u.symm i).val
  have ab : Disjoint A B := disjoint_left.mpr (fun k a b => h.1 k b a)
  have ac : Disjoint A C := disjoint_left.mpr (fun k a c => h.2 k c a)
  have sep (i j) (ne : i≠j) : Disjoint (L i) (L j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact ab | exact ac | exact dj | exact ab.symm | exact ac.symm | exact dj.symm
  have pick (f : Fin 3 → ℕ) (mem : ∀ i, f i∈L i) :
      ∃ j, S j⊆(univ : Finset (Fin 3)).image f := by
    obtain ⟨i,hi,sub⟩ := bad _ (mem 0) _ (mem 1) _ (mem 2)
    refine ⟨u ⟨i,hi⟩,?_⟩
    simp only [S,Equiv.symm_apply_apply]
    intro a ma
    have hit := sub ma
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with e|e|e
    · exact mem_image.mpr ⟨0,mem_univ _,e.symm⟩
    · exact mem_image.mpr ⟨1,mem_univ _,e.symm⟩
    · exact mem_image.mpr ⟨2,mem_univ _,e.symm⟩
  have len (i) : 2≤(L i).card := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have cap := (BKWFourDisjointPacking.rigid L S (fun _ => univ) len (fun _ => room _) sep pick
    (u ⟨x,hx⟩)).1
  simp [S] at cap
  omega

end MathPapers.Combinatorics.BKWTripleContactOverlap
