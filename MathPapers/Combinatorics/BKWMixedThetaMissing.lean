import MathPapers.Combinatorics.BKWMixedThetaSquare

namespace MathPapers.Combinatorics.BKWMixedThetaMissing
open Finset

open BKWMixedThetaSquare

def Paint (A B C D : Finset ℕ) (u v : ℕ) :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
    c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ u ≠ a ∧ u ≠ b ∧ v ≠ c ∧ v ≠ d

variable {A B C D U V : Finset ℕ} {u v : ℕ}

theorem flip (h : Paint A B C D u v) : Paint C D A B v u := by
  obtain ⟨a,p,b,q,c,r,d,s,i,j,k,l,m,n,o,t⟩ := h
  exact ⟨c,r,d,s,a,p,b,q,i.symm,k.symm,j.symm,l.symm,o,t,m,n⟩

theorem point {a b : ℕ} (h : ¬ C ⊆ {a,b}) : ∃ c ∈ C, c ≠ a ∧ c ≠ b := by
  obtain ⟨c,p,q⟩ := not_subset.mp h
  exact ⟨c,p,by simpa using q⟩

theorem fixed_side (l : 2 ≤ A.card) (r : 2 ≤ B.card) (g : 2 ≤ C.card) (h : 2 ≤ D.card)
    (x : 2 ≤ U.card) (y : 3 ≤ V.card) : ∃ u ∈ U, ∃ v ∈ V, Paint A B C D u v := by
  obtain ⟨a,p,b,q,i,j,k⟩ := pairs l r g h U
  obtain ⟨c,t,ca,cb⟩ := point i
  obtain ⟨d,s,da,db⟩ := point j
  have no : ¬ U ⊆ {a,b} := by
    intro inc
    have le := card_le_card inc
    rcases k with rfl|k
    · simp at le; omega
    exact k (eq_of_subset_of_card_le inc ((card_insert_le _ _).trans (by simpa using x)))
  obtain ⟨u,hu,ua,ub⟩ := point no
  obtain ⟨v,hv,vc,vd⟩ := spare y c d
  exact ⟨u,hu,v,hv,a,p,b,q,c,t,d,s,ca,cb,da,db,ua,ub,vc,vd⟩

theorem separate (l : 2 ≤ A.card) (r : 2 ≤ B.card) (g : 2 ≤ C.card) (h : 2 ≤ D.card)
    (x : 3 ≤ U.card) (y : 3 ≤ V.card) : ∃ u ∈ U, ∃ v ∈ V, Paint A B C D u v ∧ u ≠ v := by
  obtain ⟨a,p,b,q,i,j,k⟩ := pairs l r g h (U \ V)
  obtain ⟨c,t,ca,cb⟩ := point i
  obtain ⟨d,s,da,db⟩ := point j
  obtain ⟨u,hu,ua,ub⟩ := spare x a b
  obtain ⟨v,hv,vc,vd⟩ := spare y c d
  by_contra neg
  have eq {m n} (hm : m ∈ U) (ma : m ≠ a) (mb : m ≠ b) (hn : n ∈ V) (nc : n ≠ c)
      (nd : n ≠ d) : m = n := by
    by_contra bad
    exact neg ⟨m,hm,n,hn,⟨a,p,b,q,c,t,d,s,ca,cb,da,db,ma,mb,nc,nd⟩,bad⟩
  have uv := eq hu ua ub hv vc vd
  subst v
  have left := trapped x (i:=a) (j:=b) (t:=u) (fun _ hm ma mb => eq hm ma mb hv vc vd)
  have right := trapped y (i:=c) (j:=d) (t:=u) (fun _ hn nc nd => (eq hu ua ub hn nc nd).symm)
  rcases k with rfl|k
  · rw [left] at x
    simp at x
    have sm : ({u,a} : Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  apply k
  rw [left,right]
  ext z
  simp only [mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨w,n⟩
    exact w.resolve_left (fun e => n (.inl e))
  rintro (rfl|rfl)
  · simp [ca.symm,da.symm,ua.symm]
  simp [cb.symm,db.symm,ub.symm]

end MathPapers.Combinatorics.BKWMixedThetaMissing
