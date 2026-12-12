import MathPapers.Combinatorics.BKWTripleContactOverlap

namespace MathPapers.Combinatorics.BKWTripleContactCross
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap

theorem other (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (ha : 3≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (bad : blocks X R A B C) (b) (ba : b∈A) (bb : b∈B) : ∃ c∈C, c∈A := by
  classical
  by_contra! h
  have dj := apart X R A B C x size hx room large ha hb hc bad
  obtain ⟨v,mv,vb⟩ := twice B hb b
  have missing : ∃ c∈C, ∀ a∈A, ¬R x⊆{a,v,c} := by
    by_contra! k
    obtain ⟨c,mc⟩ := card_pos.mp (by omega : 0<C.card)
    obtain ⟨d,md,dc⟩ := twice C hc c
    obtain ⟨a,ma,p⟩ := k c mc
    obtain ⟨w,_,q⟩ := k d md
    have mem := p (show d∈R x by rw [(tri _ large _ _ _ q).1]; simp)
    have da : d≠a := fun e => h d md (e.symm ▸ ma)
    have dv : d≠v := fun e => disjoint_left.mp dj mv (e ▸ md)
    simp [da,dv,dc] at mem
  let Z := X.erase x
  let T := Z.filter (fun i => b∈R i)
  have sizeZ : Z.card=3 := by unfold Z; rw [card_erase_of_mem hx,size]
  have sub : T⊆Z := filter_subset _ _
  have supply (d) (md : d∈C) : ∃ i∈T, R i⊆{d,b} := by
    obtain ⟨i,hi,e⟩ := forced X R A B C x room large bad b ba bb d md
    exact ⟨i,mem_filter.mpr ⟨hi,by simp [e]⟩,by rw [e,pair_comm]⟩
  have cnt := (slots T R (fun _ => b) C room supply).1
  have small : (Z \ T).card≤1 := by rw [card_sdiff sub]; omega
  have get (a) (ma : a∈A.erase b) (c) (mc : c∈C) (skip : ¬R x⊆{a,v,c}) :
      ∃ i∈Z \ T, R i⊆{a,v,c} := by
    obtain ⟨i,hi,p⟩ := bad a (mem_of_mem_erase ma) v mv c mc
    have ix : i≠x := fun e => by subst i; exact skip p
    have bc : b≠c := fun e => disjoint_left.mp dj bb (e.symm ▸ mc)
    have out : b∉R i := fun hit => by
      have mem := p hit
      simp [(mem_erase.mp ma).1.symm,vb.symm,bc] at mem
    exact ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ix,hi⟩,fun a => out (mem_filter.mp a).2⟩,p⟩
  obtain ⟨c,mc,skip⟩ := missing
  have big : 2≤(A.erase b).card := by rw [card_erase_of_mem ba]; omega
  obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0<(A.erase b).card)
  obtain ⟨e,me,ea⟩ := twice _ big a
  obtain ⟨i,hi,p⟩ := get a ma c mc (skip a (mem_of_mem_erase ma))
  obtain ⟨j,hj,q⟩ := get e me c mc (skip e (mem_of_mem_erase me))
  have same := card_le_one_iff.mp small hj hi
  subst j
  have rest : R i⊆{v,c} := by
    intro k hk
    rcases mem_insert.mp (q hk) with E|E
    · exact (mem_insert.mp (p hk)).resolve_left (fun f => ea (E.symm.trans f))
    · exact E
  obtain ⟨d,md,dc⟩ := twice C hc c
  obtain ⟨l,only⟩ := key _ large v d
  obtain ⟨r,mr,rl⟩ := twice _ big l
  obtain ⟨j,hj,q⟩ := get r mr d md (fun p => rl (only r p))
  have same := card_le_one_iff.mp small hj hi
  subst j
  have mem := q (show c∈R i by rw [(pair _ (room i) _ _ rest).1]; simp)
  have cr : c≠r := fun e => h c mc (e.symm ▸ mem_of_mem_erase mr)
  have cv : c≠v := fun e => disjoint_left.mp dj mv (e ▸ mc)
  simp [cr,cv,dc.symm] at mem

theorem crossing (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (ha : 3≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (bad : blocks X R A B C) :
    (∃ b∈B, b∈A) ∧ (∃ c∈C, c∈A) := by
  rcases shared X R A B C x size hx room large (by omega) hb hc bad (apart X R A B C x size hx room large ha hb hc bad) with ⟨b,bb,ba⟩|⟨c,cc,ca⟩
  · exact ⟨⟨b,bb,ba⟩,other X R A B C x size hx room large ha hb hc bad b ba bb⟩
  · exact ⟨other X R A C B x size hx room large ha hc hb
      (BKWTripleContactSlots.reverse _ _ _ _ _ bad) c ca cc,⟨c,cc,ca⟩⟩

end MathPapers.Combinatorics.BKWTripleContactCross
