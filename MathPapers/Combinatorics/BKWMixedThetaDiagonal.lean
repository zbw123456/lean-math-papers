import MathPapers.Combinatorics.BKWMixedThetaShared

namespace MathPapers.Combinatorics.BKWMixedThetaDiagonal
open Finset

open BKWMixedThetaShared

variable {X Y E F T : Finset ℕ} {a b c d : ℕ}

theorem full (x : 5 ≤ X.card) (y : 5 ≤ Y.card) (e : 4 ≤ E.card) (f : 4 ≤ F.card)
    (s : 4 ≤ T.card) (bad : ¬ Joint X Y E F T a b) (bad' : ¬ Joint X Y E F T c d)
    (db : d ≠ b) : E = T := by
  obtain ⟨i,p,q,r,_⟩ := fresh s a b b
  obtain ⟨j,l,m,n,_⟩ := fresh s c d d
  obtain ⟨sz,ha,_⟩ := wall x y e f bad p q r
  have hc := (wall x y e f bad' l m n).2.1
  symm
  apply eq_of_subset_of_card_le _ (sz.le.trans s)
  intro k hk
  by_cases u : k = a
  · exact u ▸ ha
  by_cases v : k = b
  · by_cases w : k = c
    · exact w ▸ hc
    exact (wall x y e f bad' hk w (v ▸ db.symm)).2.2.1
  exact (wall x y e f bad hk u v).2.2.1

theorem obstruction (x : 5 ≤ X.card) (y : 5 ≤ Y.card) (e : 4 ≤ E.card) (f : 4 ≤ F.card)
    (s : 4 ≤ T.card) (bad : ¬ Joint X Y E F T a b) (bad' : ¬ Joint X Y E F T c d)
    (ca : c ≠ a) (eq : E = T) (eq' : F = T) : a = b := by
  subst E
  subst F
  by_contra ab
  obtain ⟨i,p,q,r,_⟩ := fresh s a b b
  obtain ⟨j,l,m,n,o⟩ := fresh s c d a
  have ha := (wall x y e f bad p q r).2.1
  have ax := (wall x y e f bad' l m n).2.2.2
    (mem_erase.mpr ⟨o.symm,mem_erase.mpr ⟨ca.symm,ha⟩⟩)
  have size : 2 ≤ ((T.erase a).erase i).card := by
    have := pred_card_le_card_erase (s := T) (a := a)
    have := pred_card_le_card_erase (s := T.erase a) (a := i)
    omega
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp size
  have z : 3 ≤ (X \ U).card := by
    have := card_le_card_sdiff_add_card (s:=X) (t:=U)
    omega
  have fail : ¬ BKWMixedThetaGuard.Safe Y (X \ U) T b i :=
    fun k => bad (flip ⟨i,p,r,q,U,sz,sub,k⟩)
  have h := (BKWMixedThetaGuard.force y z s fail).1
  have mem : a ∈ (T.erase b).erase i := mem_erase.mpr ⟨q.symm,mem_erase.mpr ⟨ab,ha⟩⟩
  rw [h] at mem
  exact (mem_sdiff.mp mem).2 (mem_sdiff.mpr ⟨ax,fun t =>
    (mem_erase.mp (mem_of_mem_erase (sub t))).1 rfl⟩)

theorem diagonal (x : 5 ≤ X.card) (y : 5 ≤ Y.card) (e : 4 ≤ E.card) (f : 4 ≤ F.card)
    (s : 4 ≤ T.card) (bad : ¬ Joint X Y E F T a b) (bad' : ¬ Joint X Y E F T c d)
    (ca : c ≠ a) (db : d ≠ b) : a = b := by
  exact obstruction x y e f s bad bad' ca (full x y e f s bad bad' db)
    (full y x f e s (a:=b) (b:=a) (c:=d) (d:=c)
      (fun p => bad (flip p)) (fun p => bad' (flip p)) ca)

end MathPapers.Combinatorics.BKWMixedThetaDiagonal
