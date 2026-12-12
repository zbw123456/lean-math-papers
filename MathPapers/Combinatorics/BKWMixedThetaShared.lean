import MathPapers.Combinatorics.BKWMixedThetaSolve

namespace MathPapers.Combinatorics.BKWMixedThetaShared
open Finset

open BKWMixedThetaGuard

def Joint (X Y E F T : Finset ℕ) (a b : ℕ) :=
  ∃ t ∈ T, t ≠ a ∧ t ≠ b ∧ ∃ V : Finset ℕ, V.card = 2 ∧ V ⊆ (F.erase b).erase t ∧
    Safe X (Y \ V) E a t

variable {X Y E F T D : Finset ℕ} {a b t : ℕ}

theorem fresh (h : 4 ≤ T.card) (a b c : ℕ) :
    ∃ t ∈ T, t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  have sm : ({a,b,c} : Finset ℕ).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  obtain ⟨t,p,q⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt sm h)
  exact ⟨t,p,by simpa using q⟩

theorem flip (h : Joint X Y E F T a b) : Joint Y X F E T b a := by
  obtain ⟨s,p,q,r,V,hv,sv,U,hu,su,k⟩ := h
  exact ⟨s,p,r,q,U,hu,su,V,hv,sv,by rwa [union_comm]⟩

theorem small (x : 5 ≤ X.card) (d : 3 ≤ D.card) (e : 4 ≤ E.card) (bad : ¬ Safe X D E a t) :
    E.card = 4 := by
  let S := (E.erase a).erase t
  have eq : S = X \ D := (force x d e bad).1
  have le : 2 ≤ S.card := by
    have := pred_card_le_card_erase (s := E) (a := a)
    have := pred_card_le_card_erase (s := E.erase a) (a := t)
    unfold S
    omega
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp le
  have inc : S ⊆ U := by
    intro k hk
    by_contra miss
    obtain ⟨p,q⟩ := mem_sdiff.mp (eq ▸ hk : k ∈ X \ D)
    have b : insert k D ⊆ (X \ U) ∪ D :=
      insert_subset (mem_union_left _ (mem_sdiff.mpr ⟨p,miss⟩)) subset_union_right
    have h := card_le_card b
    rw [card_insert_of_not_mem q] at h
    exact bad ⟨U,sz,sub,by omega⟩
  have lim := card_le_card inc
  have := pred_card_le_card_erase (s := E) (a := a)
  have := pred_card_le_card_erase (s := E.erase a) (a := t)
  unfold S at lim
  omega

theorem wall (x : 5 ≤ X.card) (y : 5 ≤ Y.card) (e : 4 ≤ E.card) (f : 4 ≤ F.card)
    (bad : ¬ Joint X Y E F T a b) (p : t ∈ T) (ta : t ≠ a) (tb : t ≠ b) :
    E.card = 4 ∧ a ∈ E ∧ t ∈ E ∧ (E.erase a).erase t ⊆ X := by
  have le : 2 ≤ ((F.erase b).erase t).card := by
    have := pred_card_le_card_erase (s := F) (a := b)
    have := pred_card_le_card_erase (s := F.erase b) (a := t)
    omega
  obtain ⟨V,sub,sz⟩ := le_card_iff_exists_subset_card.mp le
  have d : 3 ≤ (Y \ V).card := by
    have := card_le_card_sdiff_add_card (s:=Y) (t:=V)
    omega
  have neg : ¬ Safe X (Y \ V) E a t := fun k => bad ⟨t,p,ta,tb,V,sz,sub,k⟩
  obtain ⟨eq,u,v⟩ := force x d e neg
  exact ⟨small x d e neg,u,v,eq ▸ sdiff_subset⟩

end MathPapers.Combinatorics.BKWMixedThetaShared
