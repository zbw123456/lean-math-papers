import MathPapers.Combinatorics.BKWMixedThetaGuard

namespace MathPapers.Combinatorics.BKWMixedThetaChange
open Finset

open BKWMixedThetaPath BKWMixedThetaGuard

variable {X D E A B : Finset ℕ} {a b c d : ℕ}

theorem unique (x : 5 ≤ X.card) (z : 3 ≤ D.card) (e : 4 ≤ E.card) (bad : ¬ Safe X D E a b)
    (ca : c ≠ a) (cb : c ≠ b) : Safe X D E c d := by
  by_contra neg
  obtain ⟨eq,h,_⟩ := force x z e neg
  have p := (force x z e bad).1.trans eq.symm
  have mem : c ∈ (E.erase a).erase b := mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,h⟩⟩
  rw [p] at mem
  exact (mem_erase.mp (mem_of_mem_erase mem)).1 rfl

theorem alternate (x : 5 ≤ X.card) (z : 3 ≤ D.card) (e : 4 ≤ E.card)
    (l : 2 ≤ A.card) (r : 2 ≤ B.card) (ha : a ∈ A) (hb : b ∈ B) (ab : a ≠ b)
    (ok : Safe X D E a b) :
    ∃ c ∈ A, ∃ d ∈ B, c ≠ d ∧ Safe X D E c d ∧ (c ≠ a ∨ d ≠ b) := by
  obtain ⟨c,hc,ca⟩ := other l a
  obtain ⟨d,hd,db⟩ := other r b
  by_cases cb : c = b
  · subst c
    by_cases da : d = a
    · subst d
      exact ⟨b,hc,a,hd,ab.symm,flip ok,.inl ab.symm⟩
    by_cases s : Safe X D E a d
    · exact ⟨a,ha,d,hd,Ne.symm da,s,.inr db⟩
    exact ⟨b,hc,d,hd,db.symm,unique x z e s ab.symm db.symm,.inl ab.symm⟩
  by_cases s : Safe X D E c b
  · exact ⟨c,hc,b,hb,cb,s,.inl ca⟩
  by_cases da : d = a
  · subst d
    exact ⟨c,hc,a,hd,ca,flip (unique x z e s ca.symm ab),.inl ca⟩
  exact ⟨a,ha,d,hd,Ne.symm da,unique x z e s ca.symm ab,.inr db⟩

end MathPapers.Combinatorics.BKWMixedThetaChange
