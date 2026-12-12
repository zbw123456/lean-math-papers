import MathPapers.Combinatorics.BKWMixedThetaChange

namespace MathPapers.Combinatorics.BKWMixedThetaSolve
open Finset

open BKWMixedThetaPath BKWMixedThetaGuard BKWMixedThetaRigidity

variable {A B U V W X Y D E L R : Finset ℕ} {a b c d : ℕ}

theorem flip_paths (h : Good A B U V W X) : Good A B W X U V := by
  obtain ⟨i,p,j,q,ij,o,r⟩ := h
  exact ⟨i,p,j,q,ij,r,o⟩

theorem size (u : 3 ≤ U.card) (a : ℕ) : 2 ≤ (U.erase a).card := by
  have := pred_card_le_card_erase (s := U) (a := a)
  omega

theorem forced (l : 2 ≤ A.card) (r : 2 ≤ B.card) (u : 3 ≤ U.card) (v : 2 ≤ V.card)
    (w : 3 ≤ W.card) (x : 2 ≤ X.card)
    (bad : ¬ Good A B (U.erase a) V (W.erase b) X)
    (bad' : ¬ Good A B (U.erase c) V (W.erase d) X) : c = a := by
  have eq := rigid l r (size u a) v (size w b) x (size u c) (size w d) bad bad'
  obtain ⟨i,p,_⟩ := other l 0
  obtain ⟨j,q,ji⟩ := other r i
  obtain ⟨s,t⟩ := BKWMixedThetaRigidity.swap l r (size u a) v (size w b) x bad p q ji.symm
  have both := obstruction (size u a) v (size w b) x bad p q ji.symm s t ji (fun h => ji h.2)
  have sm : (U.erase a).card ≤ 2 := by
    rcases both with k|k <;>
      obtain ⟨z,_,_,m,_⟩ := failed (size u a) v k <;>
      rw [m] <;> exact (card_insert_le _ _).trans (by simp)
  have ha : a ∈ U := by
    by_contra neg
    rw [erase_eq_of_not_mem neg] at sm
    omega
  by_contra neg
  have hit : a ∈ U.erase c := mem_erase.mpr ⟨Ne.symm neg,ha⟩
  rw [← eq] at hit
  exact (mem_erase.mp hit).1 rfl

theorem solve (l : 2 ≤ A.card) (r : 2 ≤ B.card) (u : 3 ≤ U.card) (v : 2 ≤ V.card)
    (w : 3 ≤ W.card) (x : 2 ≤ X.card)
    (y : 5 ≤ Y.card) (z : 3 ≤ D.card) (e : 4 ≤ E.card) (ll : 2 ≤ L.card) (rr : 2 ≤ R.card)
    (ha : a ∈ L) (hb : b ∈ R) (ab : a ≠ b) (ok : Safe Y D E a b) :
    ∃ c ∈ L, ∃ d ∈ R, c ≠ d ∧ Safe Y D E c d ∧ Good A B (U.erase c) V (W.erase d) X := by
  by_cases k : Good A B (U.erase a) V (W.erase b) X
  · exact ⟨a,ha,b,hb,ab,ok,k⟩
  obtain ⟨c,hc,d,hd,cd,s,diff⟩ := BKWMixedThetaChange.alternate y z e ll rr ha hb ab ok
  refine ⟨c,hc,d,hd,cd,s,?_⟩
  by_contra neg
  rcases diff with ca|db
  · exact ca (forced l r u v w x k neg)
  exact db (forced l r w x u v (a:=b) (b:=a) (c:=d) (d:=c)
    (fun p => k (flip_paths p)) (fun p => neg (flip_paths p)))

end MathPapers.Combinatorics.BKWMixedThetaSolve
