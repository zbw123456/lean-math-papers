import MathPapers.Combinatorics.BKWMixedThetaRigidity

namespace MathPapers.Combinatorics.BKWMixedThetaGuard
open Finset

open BKWMixedThetaPath
def Safe (X D E : Finset ℕ) (a b : ℕ) :=
  ∃ U : Finset ℕ, U.card = 2 ∧ U ⊆ (E.erase a).erase b ∧ 4 ≤ ((X \ U) ∪ D).card

variable {X D E A B : Finset ℕ} {a b : ℕ}

theorem flip (h : Safe X D E a b) : Safe X D E b a := by
  unfold Safe at *
  rwa [erase_right_comm]

theorem force (x : 5 ≤ X.card) (d : 3 ≤ D.card) (e : 4 ≤ E.card) (bad : ¬ Safe X D E a b) :
    (E.erase a).erase b = X \ D ∧ a ∈ E ∧ b ∈ E := by
  let T := (E.erase a).erase b
  have large : 2 ≤ T.card := by
    have := pred_card_le_card_erase (s := E) (a := a)
    have := pred_card_le_card_erase (s := E.erase a) (a := b)
    unfold T
    omega
  have any (U : Finset ℕ) (sz : U.card = 2) (sub : U ⊆ T) : U = X \ D := by
    have sm : ((X \ U) ∪ D).card < 4 := lt_of_not_ge (fun p => bad ⟨U,sz,sub,p⟩)
    have dl : D.card < 4 := lt_of_le_of_lt (card_le_card subset_union_right) sm
    have size := card_le_card_sdiff_add_card (s:=X) (t:=D)
    symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro k hk
    obtain ⟨hx,out⟩ := mem_sdiff.mp hk
    by_contra miss
    have inc : insert k D ⊆ (X \ U) ∪ D :=
      insert_subset (mem_union_left _ (mem_sdiff.mpr ⟨hx,miss⟩)) subset_union_right
    have h := card_le_card inc
    rw [card_insert_of_not_mem out] at h
    omega
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp large
  have exactT : T = U := by
    apply Subset.antisymm _ sub
    intro k hk
    by_contra out
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < U.card by omega)
    have p : insert k (U.erase j) ⊆ T := insert_subset hk ((erase_subset _ _).trans sub)
    have q : (insert k (U.erase j)).card = 2 := by
      rw [card_insert_of_not_mem (fun z => out (mem_of_mem_erase z)),card_erase_of_mem hj,sz]
    have eq := (any _ q p).trans (any _ sz sub).symm
    exact out (eq ▸ mem_insert_self _ _)
  have size := congrArg Finset.card exactT
  simp only [T,card_erase_eq_ite,sz,mem_erase] at size
  refine ⟨exactT.trans (any _ sz sub),?_⟩
  split_ifs at size <;> first | omega | aesop

end MathPapers.Combinatorics.BKWMixedThetaGuard
