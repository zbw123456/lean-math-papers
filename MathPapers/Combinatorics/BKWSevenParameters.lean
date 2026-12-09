import MathPapers.Combinatorics.BKWSevenThreshold

/-! The two uses of the total-colouring exceptions are distinct: the strict
half-degree test in (8) and the q = r = 2 regular case in (9). -/
namespace MathPapers.Combinatorics.BKWSevenParameters
open BKWSevenThreshold

theorem admissible_half {k p D eps : ℕ} (p2 : 2 ≤ p) (big : k+p ≤ D)
    (bit : eps ≤ 1) (total : eps=1 → totalAllowed D k p) :
    2*(k+(q p-1))+eps ≤ D+k := by
  obtain ⟨le,eq⟩ := half_bound p2
  by_cases e : eps=1
  · rcases total e with ⟨a,b,_⟩ | extra
    · have h : 2*(q p-1) ≠ p := fun h => (eq.mp h).elim a b
      omega
    · omega
  · omega

theorem regular_room {k p D eps : ℕ} (pk : 0<k) (p2 : 2 ≤ p) (big : k+p ≤ D)
    (bit : eps ≤ 1) (total : eps=1 → totalAllowed D k p) (rr : r p=q p) :
    3*(k+q p)/2+2*eps ≤ D+k-1+eps := by
  obtain ⟨q1,_,eq,_⟩ := row_spec p
  rw [rr] at eq
  have sq := twice_choose (q p)
  by_cases two : q p ≤ 2
  · have low : q p=2 := by
      by_contra fail
      have one : q p=1 := by omega
      simp [one] at eq; omega
    rw [low] at eq ⊢
    norm_num at eq
    by_cases e : eps=1
    · rcases total e with ⟨_,_,a⟩|extra <;> omega
    · omega
  · obtain ⟨a,qa⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ q p)
    have h : 3*q p+3 ≤ 2*p := by rw [qa] at sq eq ⊢; nlinarith
    omega

end MathPapers.Combinatorics.BKWSevenParameters
