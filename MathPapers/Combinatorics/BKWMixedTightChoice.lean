import MathPapers.Combinatorics.BKWMixedPackResult

/-! A choice on one side of a bundle that works for every later choice on the other side. -/
namespace MathPapers.Combinatorics.BKWMixedTightChoice
open Finset

theorem pair (X Y R S T : Finset ℕ) (a : 5 ≤ X.card) (b : 5 ≤ Y.card)
    (r : 3 ≤ R.card) (s : 2 ≤ S.card) (t : 2 ≤ T.card) :
    ∃ z ∈ R, ∃ e ∈ S, e ≠ z ∧ ∀ w, ∃ f ∈ T, f ≠ w ∧
      4 ≤ ((X.erase z).erase e ∪ (Y.erase w).erase f).card := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp t
  have four : 4 ≤ (Y.erase p).card :=
    (Nat.sub_le_sub_right b 1).trans (pred_card_le_card_erase ..)
  have three : 3 ≤ ((Y.erase p).erase q).card :=
    (Nat.sub_le_sub_right four 1).trans (pred_card_le_card_erase ..)
  obtain ⟨z,hz,ok⟩ := BKWMixedChainHall.protect _ X R three a r
  obtain ⟨e,he⟩ := card_pos.mp
    (le_trans (Nat.sub_le_sub_right s 1) (pred_card_le_card_erase (s := S) (a := z)))
  refine ⟨z,hz,e,mem_of_mem_erase he,(mem_erase.mp he).1,?_⟩
  intro w
  have joint := ok e
  rw [union_comm] at joint
  by_cases wp : w=p
  · subst w; exact ⟨q,hq,pq.symm,joint⟩
  by_cases wq : w=q
  · subst w; exact ⟨p,hp,pq,by rwa [erase_right_comm (s := Y)]⟩
  have size : 2 ≤ ({p,q} : Finset ℕ).card := by simp [pq]
  have xc : 4 ≤ (X.erase z).card :=
    (Nat.sub_le_sub_right a 1).trans (pred_card_le_card_erase ..)
  have xd : 3 ≤ ((X.erase z).erase e).card :=
    (Nat.sub_le_sub_right xc 1).trans (pred_card_le_card_erase ..)
  obtain ⟨f,hf,wide⟩ := BKWCrownBundleHall.choose_extra (Y.erase w) _ _ 4
    (le_trans (Nat.sub_le_sub_right b 1) (pred_card_le_card_erase ..))
    (show 4 ≤ ((X.erase z).erase e).card + 1 by omega) size
  rw [union_comm] at wide
  simp only [mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact ⟨_,hp,Ne.symm wp,wide⟩
  · exact ⟨_,hq,Ne.symm wq,wide⟩

theorem clique {I : Type} [DecidableEq I] (B : Finset I) (P : I → Finset ℕ) {x y : I}
    (size : B.card = 4) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (all : ∀ i ∈ B, 4 ≤ (P i).card) (sx : 5 ≤ (P x).card) (sy : 5 ≤ (P y).card)
    (z w e f : ℕ) (wide : 4 ≤ (((P x).erase z).erase e ∪ ((P y).erase w).erase f).card) :
    ∃ a : I → ℕ, Set.InjOn a B ∧ (∀ i ∈ B, a i ∈ P i) ∧ a x ≠ z ∧ a y ≠ w ∧
      (∀ i ∈ B, i ≠ y → a i ≠ e) ∧ (∀ i ∈ B, i ≠ x → a i ≠ f) := by
  let Q (i) := if i=x then ((P x).erase z).erase e else if i=y then ((P y).erase w).erase f
    else ((P i).erase e).erase f
  have qx : Q x = ((P x).erase z).erase e := if_pos rfl
  have qy : Q y = ((P y).erase w).erase f := by simp [Q,ne.symm]
  have sub (A : Finset ℕ) (p q) : A.card - 2 ≤ ((A.erase p).erase q).card := by
    have := pred_card_le_card_erase (s := A) (a := p)
    have := pred_card_le_card_erase (s := A.erase p) (a := q)
    omega
  have x3 : 3 ≤ (Q x).card := qx.symm ▸ (Nat.sub_le_sub_right sx 2).trans (sub _ z e)
  have y3 : 3 ≤ (Q y).card := qy.symm ▸ (Nat.sub_le_sub_right sy 2).trans (sub _ w f)
  have two (i) (hi : i ∈ B) : 2 ≤ (Q i).card := by
    by_cases ix : i=x
    · subst i; omega
    by_cases iy : i=y
    · subst i; omega
    simp only [Q,if_neg ix,if_neg iy]
    exact (Nat.sub_le_sub_right (all i hi) 2).trans (sub _ e f)
  obtain ⟨a,inj,mem⟩ := BKWMixedChainHall.hall B Q size hx hy ne two x3 y3 (by rwa [qx,qy])
  have ax := mem x hx
  have ay := mem y hy
  rw [qx] at ax
  rw [qy] at ay
  refine ⟨a,inj,?_,(mem_erase.mp (mem_of_mem_erase ax)).1,(mem_erase.mp (mem_of_mem_erase ay)).1,?_,?_⟩
  · intro i hi
    have p := mem i hi
    unfold Q at p
    split_ifs at p <;> first | subst i; exact mem_of_mem_erase (mem_of_mem_erase p)
                             | exact mem_of_mem_erase (mem_of_mem_erase p)
  · intro i hi iy
    have p := mem i hi
    simp only [Q,if_neg iy] at p
    split at p
    · exact (mem_erase.mp p).1
    exact (mem_erase.mp (mem_of_mem_erase p)).1
  · intro i hi ix
    have p := mem i hi
    simp only [Q,if_neg ix] at p
    split at p <;> exact (mem_erase.mp p).1

end MathPapers.Combinatorics.BKWMixedTightChoice
