import MathPapers.Combinatorics.BKWMixedHoldExample

namespace MathPapers.Combinatorics.BKWMixedThetaPath
open Finset

def Pass (U V : Finset ℕ) (a b : ℕ) :=
  ∃ x ∈ U, x ≠ a ∧ ∃ y ∈ V, y ≠ b ∧ x ≠ y

def Good (A B U V W X : Finset ℕ) :=
  ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ Pass U V a b ∧ Pass W X a b

variable {A B U V W X : Finset ℕ} {a b : ℕ}

theorem other (u : 2 ≤ U.card) (a : ℕ) : ∃ t ∈ U, t ≠ a := by
  obtain ⟨t,p,q⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({a} : Finset ℕ).card < U.card by simp; omega)
  exact ⟨t,p,by simpa using q⟩

theorem tight (u : 2 ≤ U.card) (ha : ∀ x ∈ U, x ≠ a → x = b) :
    U = {a,b} := by
  have sub : U ⊆ {a,b} := by
    intro x p
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (ha x p)
  apply eq_of_subset_of_card_le sub
  exact (card_insert_le _ _).trans (by simpa using u)

theorem failed (u : 2 ≤ U.card) (v : 2 ≤ V.card) (bad : ¬ Pass U V a b) :
    ∃ t, t ≠ a ∧ t ≠ b ∧ U = {a,t} ∧ V = {b,t} := by
  obtain ⟨t,ht,ta⟩ := other u a
  obtain ⟨s,hs,sb⟩ := other v b
  have eq : t = s := by
    by_contra q
    exact bad ⟨t,ht,ta,s,hs,sb,q⟩
  subst s
  exact ⟨t,ta,sb,tight u (fun x p q => by
    by_contra ne
    exact bad ⟨x,p,q,t,hs,sb,ne⟩),tight v (fun y p q => by
    by_contra ne
    exact bad ⟨t,ht,ta,y,p,q,Ne.symm ne⟩)⟩

theorem fixed (u : 2 ≤ U.card) (v : 2 ≤ V.card) (ab : a ≠ b) (bad : ¬ Pass U V a b)
    {c d : ℕ} (_cd : c ≠ d) (bad' : ¬ Pass U V c d) : a = c ∧ b = d := by
  obtain ⟨t,ta,tb,p,q⟩ := failed u v bad
  obtain ⟨s,sc,sd,r,k⟩ := failed u v bad'
  have ac : a ∈ U := by simp [p]
  have bd : b ∈ V := by simp [q]
  have au : a ∉ V := by simp [q,ab,ta.symm]
  have bv : b ∉ U := by simp [p,ab.symm,tb.symm]
  simp [r,k] at ac bd au bv
  exact ⟨ac.resolve_right au.2,bd.resolve_right bv.2⟩

end MathPapers.Combinatorics.BKWMixedThetaPath
