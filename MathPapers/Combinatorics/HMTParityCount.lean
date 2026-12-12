import MathPapers.Combinatorics.HMTSelectorParity

/-! The parity encoding counts the chosen odd-labelled endpoints exactly as in HMT. -/
namespace MathPapers.Combinatorics.HMTParityCount
open Finset HMTSelectorParity

def count {k} (f : Bits k) : ℕ := ∑ i, (f i).toNat

theorem count_tail {k} (f : Bits (k+1)) : count f = (f 0).toNat + count (Fin.tail f) := by
  simp only [count,Fin.sum_univ_succ,Fin.tail]

theorem parity_count {k} (f : Bits k) : (parity f).toNat = count f % 2 := by
  induction k with
  | zero => simp [parity,count]
  | succ k ih =>
    have h := ih (Fin.tail f)
    rw [count_tail]
    simp only [parity]
    cases eq : f 0 <;> cases ep : parity (Fin.tail f) <;> simp [eq,ep,Bool.toNat] at h ⊢ <;> omega

theorem mirror_count {k} (f : Bits k) : count f + count (mirror f) = k := by
  unfold count
  rw [←sum_add_distrib]
  calc
    (∑ i, ((f i).toNat + (mirror f i).toNat)) = ∑ _ : Fin k, 1 := by
      apply sum_congr rfl
      intro i _
      cases eq : f i <;> simp [mirror,eq]
    _ = _ := by simp

theorem outside_count {k} (f : Bits k) : outside f ↔ count f % 2 = 1 := by
  rw [←parity_count,outside]
  cases parity f <;> decide

theorem inside_count {k} (f : Bits k) : inside f ↔ count f % 2 = k % 2 := by
  have yes := parity_count (mirror f)
  have size := mirror_count f
  unfold inside
  cases eq : parity (mirror f) <;> simp [eq] at yes ⊢ <;> omega

end MathPapers.Combinatorics.HMTParityCount
