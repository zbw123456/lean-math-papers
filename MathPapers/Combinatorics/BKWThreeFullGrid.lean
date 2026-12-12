import MathPapers.Combinatorics.BKWThreeFullPairs

namespace MathPapers.Combinatorics.BKWThreeFullGrid
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs

theorem point (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (size : X.card=4) (room : ∀ i∈X, 2≤(R i).card) (two : (tightRows X R).card≤2)
    (big : 2≤C.card) (bad : blocks X R A B C) (c) (ca : c∈A) (cb : c∈B)
    (a) (ha : a∈A.erase c) (b) (hb : b∈B.erase c) :
    ∀ x∈X \ tightRows X R, ∃ d∈C, R x={a,b,d} := by
  obtain ⟨eq,_,num,_⟩ := plane X R A B C room two big bad c ca cb
  let T := X \ tightRows X R
  have count : T.card=2 := by
    unfold T
    rw [card_sdiff (show tightRows X R⊆X from filter_subset _ _),size,num]
  have ask := alt X R A B C room two big bad c ca cb a ha b hb
  choose i hit row using fun d : ↥C => (ask d.val d.property).2.2.2
  let f (d : ↥C) : ↥T := ⟨i d,hit d⟩
  have inj : Function.Injective f := by
    intro d e h
    have same : i d=i e := congrArg Subtype.val h
    have p := (row d).symm.trans ((congrArg R same).trans (row e))
    have mem : d.val∈({a,b,e.val} : Finset ℕ) := p ▸ (by simp : d.val∈({a,b,d.val} : Finset ℕ))
    have no := ask d.val d.property
    simp only [mem_insert,mem_singleton,no.2.1,no.2.2.1,false_or] at mem
    exact Subtype.ext mem
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,eq,count]⟩).surjective
  intro x hx
  obtain ⟨d,h⟩ := onto ⟨x,hx⟩
  have e : i d=x := congrArg Subtype.val h
  exact ⟨d.val,d.property,e ▸ row d⟩

theorem collision (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (size : X.card=4) (room : ∀ i∈X, 2≤(R i).card) (two : (tightRows X R).card≤2)
    (ha : 2≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (bad : blocks X R A B C)
    (c) (ca : c∈A) (cb : c∈B) : A.card=2 ∧ B.card=2 ∧ C.card=2 := by
  obtain ⟨eq,_,num,_⟩ := plane X R A B C room two hc bad c ca cb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(X \ tightRows X R).card by
    rw [card_sdiff (show tightRows X R⊆X from filter_subset _ _),size,num]; decide)
  obtain ⟨a,ma⟩ := card_pos.mp (by have := pred_card_le_card_erase (s:=A) (a:=c); omega : 0<(A.erase c).card)
  obtain ⟨b,mb⟩ := card_pos.mp (by have := pred_card_le_card_erase (s:=B) (a:=c); omega : 0<(B.erase c).card)
  have pick := point X R A B C size room two hc bad c ca cb
  have neq := alt X R A B C room two hc bad c ca cb
  obtain ⟨d,hd,p⟩ := pick a ma b mb x hx
  have left : A⊆{c,a} := by
    intro u hu
    by_cases same : u=c
    · exact mem_insert.mpr (.inl same)
    have h := mem_erase.mpr ⟨same,hu⟩
    obtain ⟨_,_,p'⟩ := pick u h b mb x hx
    have e : u∈R x := by rw [p']; simp
    rw [p] at e
    have k := neq u h b mb d hd
    simp only [mem_insert,mem_singleton,k.1,k.2.1.symm,or_false] at e
    exact mem_insert.mpr (.inr (mem_singleton.mpr e))
  have right : B⊆{c,b} := by
    intro u hu
    by_cases same : u=c
    · exact mem_insert.mpr (.inl same)
    have h := mem_erase.mpr ⟨same,hu⟩
    obtain ⟨_,_,p'⟩ := pick a ma u h x hx
    have e : u∈R x := by rw [p']; simp
    rw [p] at e
    have k := neq a ma u h d hd
    simp only [mem_insert,mem_singleton,k.1.symm,k.2.2.1.symm,false_or,or_false] at e
    exact mem_insert.mpr (.inr (mem_singleton.mpr e))
  exact ⟨le_antisymm ((card_le_card left).trans Finset.card_le_two) ha,
    le_antisymm ((card_le_card right).trans Finset.card_le_two) hb,eq⟩

end MathPapers.Combinatorics.BKWThreeFullGrid
