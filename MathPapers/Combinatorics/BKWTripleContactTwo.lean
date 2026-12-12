import MathPapers.Combinatorics.BKWTripleContactColumn

namespace MathPapers.Combinatorics.BKWTripleContactTwo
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
open BKWTripleContactRows
open BKWTripleContactFlags
open BKWTripleContactColumn BKWThreeFullGrid

theorem unique (X : Nodes n) (R : Fin n → Finset ℕ) (C : Finset ℕ)
    (small : (tightRows X R).card≤2) (hc : 2≤C.card) (c) (no : c∉C)
    (produce : ∀ d∈C, ∃ i∈tightRows X R, R i={c,d})
    (b) (out : b∉C) (d) (_hd : d∈C)
    (i) (hi : i∈tightRows X R) (ri : R i={c,d}) (j) (hj : j∈tightRows X R)
    (sub : R j⊆{c,b,d}) : j=i := by
  obtain ⟨e,he,ed⟩ := twice C hc d
  obtain ⟨k,hk,rk⟩ := produce e he
  have ec : e≠c := fun a => no (a ▸ he)
  have eb : e≠b := fun a => out (a ▸ he)
  have ki : k≠i := by
    rintro rfl
    have mem : e∈R k := by simp [rk]
    simp [ri,ec,ed] at mem
  have eq : tightRows X R={k,i} := (eq_of_subset_of_card_le
    (show ({k,i} : Nodes n)⊆tightRows X R by simp [insert_subset_iff,hi,hk]) (by simpa [ki] using small)).symm
  rw [eq] at hj
  rcases mem_insert.mp hj with p|p
  · subst j
    have := sub (show e∈R k by simp [rk])
    simp [ec,eb,ed] at this
  exact mem_singleton.mp p

theorem tight_full (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (size : X.card=4) (room : ∀ i, 2≤(R i).card) (small : (tightRows X R).card≤2)
    (ha : 2≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (h : flagged G y z t X R A B C)
    (c) (ca : c∈A) (cb : c∈B) (i) (hi : i∈tightRows X R) :
    allThree G y z t i := by
  have bad := projection _ _ _ _ _ _ _ _ _ h
  obtain ⟨_,no,_,_⟩ := plane X R A B C (fun u _ => room u) small hc bad c ca cb
  have produce (d) (hd : d∈C) : ∃ j∈tightRows X R, R j={c,d} := by
    obtain ⟨j,hj,sub⟩ := bad c ca c cb d hd
    rw [insert_eq_of_mem (mem_insert_self c {d})] at sub
    exact ⟨j,mem_filter.mpr ⟨hj,(card_le_card sub).trans Finset.card_le_two⟩,
      (pair _ (room j) _ _ sub).1⟩
  have entries (d) (hd : d∈C) : ∃ j∈tightRows X R, R j⊆{d,c} := by
    obtain ⟨j,hj,eq⟩ := produce d hd
    exact ⟨j,hj,by rw [eq,pair_comm]⟩
  obtain ⟨d,hd,sub⟩ := (slots _ R (fun _ => c) C room entries).2 (small.trans hc) i hi
  have ri : R i={c,d} := by rw [(pair _ (room i) _ _ sub).1,pair_comm]
  have dc : d≠c := fun eq => no (eq ▸ hd)
  obtain ⟨a,ma,ac⟩ := twice A ha c
  obtain ⟨b,mb,bc⟩ := twice B hb c
  have ae : a∈A.erase c := mem_erase.mpr ⟨ac,ma⟩
  have be : b∈B.erase c := mem_erase.mpr ⟨bc,mb⟩
  have separate := alt X R A B C (fun u _ => room u) small hc bad c ca cb a ae b be
  have na : a∉C := fun u => (separate a u).2.1 rfl
  have nb : b∉C := fun u => (separate b u).2.2.1 rfl
  have narrow (v) (hv : v∈X) (w) (p : R v⊆{c,w,d}) : v∈tightRows X R := by
    by_contra miss
    obtain ⟨r,hr,e⟩ := point X R A B C size (fun u _ => room u) small hc bad c ca cb
      a ae b be v (mem_sdiff.mpr ⟨hv,miss⟩)
    have big : 3≤(R v).card := by
      by_contra! h'
      exact miss (mem_filter.mpr ⟨hv,by omega⟩)
    have mem : c∈R v := by rw [(tri _ big _ _ _ p).1]; simp
    have rc : r≠c := fun eq => no (eq ▸ hr)
    simp [e,ac.symm,bc.symm,rc.symm] at mem
  obtain ⟨j,hj,p,q⟩ := h c ca b mb d hd
  have ji := BKWTripleContactTwo.unique X R C small hc c no produce b nb d hd i hi ri j
    (narrow j hj b p) p
  subst j
  obtain ⟨k,hk,r,s⟩ := h a ma c cb d hd
  rw [insert_comm] at r
  have ki := BKWTripleContactTwo.unique X R C small hc c no produce a na d hd i hi ri k
    (narrow k hk a r) r
  subst k
  have db := (separate d hd).2.2.1
  have ci : c∈R i := by simp [ri]
  exact ⟨by simpa [bc.symm,dc.symm] using q c ci,
    by simpa [ac.symm,dc.symm] using s c ci,
    by simpa [dc,db] using q d (by simp [ri])⟩

end MathPapers.Combinatorics.BKWTripleContactTwo
