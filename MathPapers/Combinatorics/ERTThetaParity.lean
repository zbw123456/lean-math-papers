import MathPapers.Combinatorics.ERTTheta

/-! The even length in the theta theorem is necessary on the same graph family. -/
namespace MathPapers.Combinatorics.ERTThetaParity

open Finset ERTTheta

theorem even_of_binary (n : ℕ) (c : Point n → ℕ) (two : ∀ v, c v < 2)
    (proper : ∀ u v, (theta n).Adj u v → c u ≠ c v) : (n+1)%2=0 := by
  let val (i : Fin (n+2)) := c (.inl i)
  have last : val 0 = val (Fin.last (n+1)) := by
    have a := proper (.inl 0) (.inr false) (Or.inl rfl)
    have b := proper (.inl (Fin.last (n+1))) (.inr false) (Or.inr rfl)
    have := two (.inl 0)
    have := two (.inl (Fin.last (n+1)))
    have := two (.inr false)
    dsimp [val]
    omega
  have sp (i : Fin (n+2)) : val i = (val 0+i.val)%2 := by
    induction i using Fin.induction with
    | zero => simpa only [Fin.val_zero,Nat.add_zero] using (Nat.mod_eq_of_lt (two (.inl 0))).symm
    | succ i ih =>
      have ne : val i.castSucc ≠ val i.succ := proper _ _ (Or.inl rfl)
      have a : val i.castSucc < 2 := two _
      have b : val i.succ < 2 := two _
      rw [Fin.val_succ]
      simp only [Fin.coe_castSucc] at ih
      omega
  have := sp (Fin.last (n+1))
  simp only [Fin.val_last] at this
  have small : val 0 < 2 := two _
  omega

theorem iff_even (n : ℕ) :
    (∀ L : Point n → Finset ℕ, (∀ v, 2 ≤ (L v).card) →
      ∃ c : Point n → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, (theta n).Adj u v → c u ≠ c v) ↔
      (n+1)%2=0 := by
  refine ⟨?_,theta_two_choosable n⟩
  intro choose
  obtain ⟨c,mem,proper⟩ := choose (fun _ => range 2) (by simp)
  exact even_of_binary n c (fun v => mem_range.mp (mem v)) proper

end MathPapers.Combinatorics.ERTThetaParity
