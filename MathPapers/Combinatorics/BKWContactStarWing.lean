import MathPapers.Combinatorics.BKWContact

namespace MathPapers.Combinatorics.BKWContactStarWing
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWContactLast
open BKWContactClean
open BKWThreeFullPairs

def fails (A : Nodes n) (R : Fin n → Finset ℕ) (Z : Finset ℕ) (c : ℕ) :=
  ∀ d∈Z, ∃ i∈A, R i⊆{c,d}

theorem shape (A : Nodes n) (R : Fin n → Finset ℕ) (Z : Finset ℕ) (c : ℕ)
    (size : A.card=2) (room : ∀ i, 2≤(R i).card) (big : 2≤Z.card)
    (h : fails A R Z c) : Z.card=2 ∧ ∀ i∈A, (R i).card≤2 ∧ c∈R i := by
  have two : (tightRows A R).card≤2 := (card_le_card (filter_subset _ _)).trans size.le
  have cover : blocks A R {c} {c} Z := by
    intro a ha b hb d hd
    rw [mem_singleton] at ha hb
    subst a; subst b
    simpa using h d hd
  obtain ⟨eq,_,num,all⟩ := plane A R _ _ Z (fun i _ => room i) two big cover c
    (mem_singleton_self _) (mem_singleton_self _)
  have full : tightRows A R=A := eq_of_subset_of_card_le (filter_subset _ _) (num.symm ▸ size.le)
  exact ⟨eq,fun i hi => by
    have mem : i∈tightRows A R := by rw [full]; exact hi
    exact ⟨(mem_filter.mp mem).2,all i mem⟩⟩

theorem single (A : Nodes n) (R : Fin n → Finset ℕ) (Z : Finset ℕ)
    (size : A.card=2) (room : ∀ i, 2≤(R i).card) (big : 2≤Z.card)
    (c d : ℕ) (h : fails A R Z c) (k : fails A R Z d) : c=d := by
  have all := (BKWContactStarWing.shape A R Z d size room big k).2
  by_contra ne
  obtain ⟨a,ma⟩ := card_pos.mp (show 0<(Z.erase d).card by
    have := pred_card_le_card_erase (s:=Z) (a:=d); omega)
  obtain ⟨i,hi,sub⟩ := h a (mem_of_mem_erase ma)
  have mem := sub (all i hi).2
  rcases mem_insert.mp mem with e|e
  · exact ne e.symm
  · exact (mem_erase.mp ma).1 (mem_singleton.mp e).symm

theorem both (A B : Nodes n) (R : Fin n → Finset ℕ) (y z t : Fin n)
    (asize : A.card=2) (bsize : B.card=2) (room : ∀ i, 2≤(R i).card)
    (h : ∀ c∈R y, fails A R (R z) c ∨ fails B R (R t) c) :
    (R y).card=2 ∧ (R z).card=2 ∧ (R t).card=2 ∧ ∀ u∈A ∪ B, (R u).card≤2 := by
  classical
  let L := (R y).filter (fails A R (R z))
  let M := (R y).filter (fails B R (R t))
  have a : L.card≤1 := card_le_one.mpr fun c hc d hd =>
    single A R _ asize room (room z) c d (mem_filter.mp hc).2 (mem_filter.mp hd).2
  have b : M.card≤1 := card_le_one.mpr fun c hc d hd =>
    single B R _ bsize room (room t) c d (mem_filter.mp hc).2 (mem_filter.mp hd).2
  have sub : R y⊆L ∪ M := fun c hc => mem_union.mpr ((h c hc).imp
    (fun p => mem_filter.mpr ⟨hc,p⟩) (fun p => mem_filter.mpr ⟨hc,p⟩))
  have cap := (card_le_card sub).trans (card_union_le _ _)
  have := room y
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<M.card by omega)
  obtain ⟨p,q⟩ := BKWContactStarWing.shape A R _ c asize room (room z) (mem_filter.mp hc).2
  obtain ⟨r,s⟩ := BKWContactStarWing.shape B R _ d bsize room (room t) (mem_filter.mp hd).2
  exact ⟨by omega,p,r,fun u hu => (mem_union.mp hu).elim (fun k => (q u k).1) (fun k => (s u k).1)⟩

end MathPapers.Combinatorics.BKWContactStarWing
