import MathPapers.Combinatorics.BKWFourMixed

namespace MathPapers.Combinatorics.BKWThreeFullPairs
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def blocks (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) :=
  ∀ a∈A, ∀ b∈B, ∀ d∈C, ∃ i∈X, R i⊆{a,b,d}

def tightRows (X : Nodes n) (R : Fin n → Finset ℕ) := X.filter fun i => (R i).card≤2

theorem plane (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (room : ∀ i∈X, 2≤(R i).card) (two : (tightRows X R).card≤2) (big : 2≤C.card)
    (bad : blocks X R A B C) (c) (ca : c∈A) (cb : c∈B) :
    C.card=2 ∧ c∉C ∧ (tightRows X R).card=2 ∧ ∀ i∈tightRows X R, c∈R i := by
  have pair (d) (hd : d∈C) : ∃ i∈tightRows X R, R i={c,d} := by
    obtain ⟨i,hi,sub⟩ := bad c ca c cb d hd
    rw [insert_eq_of_mem (mem_insert_self c {d})] at sub
    exact ⟨i,mem_filter.mpr ⟨hi,(card_le_card sub).trans Finset.card_le_two⟩,
      eq_of_subset_of_card_le sub (Finset.card_le_two.trans (room i hi))⟩
  have no : c∉C := by
    intro h
    obtain ⟨i,hi,e⟩ := pair c h
    have := room i (mem_filter.mp hi).1
    rw [e] at this
    simp at this
  choose i hit row using fun d : ↥C => pair d.val d.property
  let f (d : ↥C) : ↥(tightRows X R) := ⟨i d,hit d⟩
  have inj : Function.Injective f := by
    intro d e h
    have eq : i d=i e := congrArg Subtype.val h
    have p := (row d).symm.trans ((congrArg R eq).trans (row e))
    have mem : d.val∈({c,e.val} : Finset ℕ) := p ▸ (by simp : d.val∈({c,d.val} : Finset ℕ))
    exact Subtype.ext (mem_singleton.mp ((mem_insert.mp mem).resolve_left (fun h => no (h ▸ d.property))))
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe];omega⟩).surjective
  refine ⟨by omega,no,by omega,fun x hx => ?_⟩
  obtain ⟨d,h⟩ := onto ⟨x,hx⟩
  have eq : i d=x := congrArg Subtype.val h
  rw [←eq,row]
  simp

theorem alt (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (room : ∀ i∈X, 2≤(R i).card) (two : (tightRows X R).card≤2) (big : 2≤C.card)
    (bad : blocks X R A B C) (c) (ca : c∈A) (cb : c∈B)
    (a) (ha : a∈A.erase c) (b) (hb : b∈B.erase c) (d) (hd : d∈C) :
    a≠b ∧ d≠a ∧ d≠b ∧ ∃ i∈X \ tightRows X R, R i={a,b,d} := by
  obtain ⟨_,no,_,all⟩ := plane X R A B C room two big bad c ca cb
  obtain ⟨ac,am⟩ := mem_erase.mp ha
  obtain ⟨bc,bm⟩ := mem_erase.mp hb
  obtain ⟨i,hi,sub⟩ := bad a am b bm d hd
  have out : i∉tightRows X R := by
    intro h
    have mem := sub (all i h)
    simp only [mem_insert,mem_singleton,Ne.symm ac,Ne.symm bc,false_or] at mem
    exact no (mem.symm ▸ hd)
  have size : 3≤(R i).card := by
    by_contra! h
    exact out (mem_filter.mpr ⟨hi,by omega⟩)
  have full := size.trans (card_le_card sub)
  have cap : ({a,b,d} : Finset ℕ).card≤3 := (card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have first : a∉({b,d} : Finset ℕ) := by
    intro h
    rw [insert_eq_of_mem h] at full
    exact (by decide : ¬3≤2) (full.trans Finset.card_le_two)
  simp only [mem_insert,mem_singleton,not_or] at first
  refine ⟨first.1,Ne.symm first.2,?_,i,mem_sdiff.mpr ⟨hi,out⟩,eq_of_subset_of_card_le sub (cap.trans size)⟩
  intro h; subst d
  rw [insert_eq_of_mem (mem_singleton_self b)] at full
  exact (by decide : ¬3≤2) (full.trans Finset.card_le_two)

end MathPapers.Combinatorics.BKWThreeFullPairs
