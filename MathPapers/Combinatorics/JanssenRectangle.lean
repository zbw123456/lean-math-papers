import MathPapers.Combinatorics.AlonTarsi

/-! Local ranks for the circulant rectangle of Janssen's Lemma 2.4 at
r = t − 1. The proof of uniqueness uses the first and second moments of
the same rank permutations as the published induction. -/
namespace MathPapers.Combinatorics.JanssenRectangle

open Finset
variable {r : ℕ}

def rowRank (i : Fin r) (j : Fin (r+1)) : ℕ :=
  if i.val + j.val < r+1 then i.val + j.val else i.val + j.val - (r+1)

def high (i : Fin r) (j : Fin (r+1)) : ℕ :=
  if j.val ≠ 0 ∧ i.val + j.val < r+1 then 1 else 0

def colRank (i : Fin r) (j : Fin (r+1)) : ℕ := r + high i j - rowRank i j

theorem row_le (i : Fin r) (j : Fin (r+1)) : rowRank i j ≤ r := by
  unfold rowRank; split <;> omega

theorem col_bounds (i : Fin r) (j : Fin (r+1)) : 0 < colRank i j ∧ colRank i j ≤ r := by
  unfold colRank rowRank high; split <;> split <;> omega

theorem row_injective (i : Fin r) : Function.Injective (rowRank i) := by
  intro j k h; apply Fin.ext
  unfold rowRank at h; split at h <;> split at h <;> omega

theorem col_injective (j : Fin (r+1)) : Function.Injective (fun i => colRank i j) := by
  intro i k h; apply Fin.ext
  change colRank i j = colRank k j at h
  unfold colRank rowRank high at h
  split_ifs at h <;> omega

theorem edge_profile (i : Fin r) (j : Fin (r+1)) :
    rowRank i j + colRank i j = r + high i j := by
  have := row_le i j
  unfold colRank; omega

def offset (r : ℕ) (j : Fin (r+1)) : ℤ :=
  (r+1 : ℤ) * (r + if j.val = 0 then 0 else 1) - j.val

theorem potential (i : Fin r) (j : Fin (r+1)) :
    (r : ℤ) * rowRank i j + (r+1 : ℤ) * colRank i j = offset r j - i.val := by
  have hp := edge_profile i j
  have hp' : (rowRank i j : ℤ) + colRank i j = r + high i j := by exact_mod_cast hp
  have form : (rowRank i j : ℤ) = i.val + (j.val : ℤ) -
      (r+1 : ℤ) * ((if j.val = 0 then 0 else 1) - (high i j : ℤ)) := by
    unfold rowRank high
    split_ifs <;> push_cast <;> omega
  unfold offset
  linear_combination (r+1 : ℤ) * hp' - form

/-- Two arrays with the reference row moments, column moments and cell sums
must agree cell by cell. Subtracting the weighted moments gives a sum of squares. -/
theorem rigidity (R C : Fin r → Fin (r+1) → ℤ)
    (rs : ∀ i, ∑ j, R i j = ∑ j, (rowRank i j : ℤ))
    (rsq : ∀ i, ∑ j, (R i j)^2 = ∑ j, (rowRank i j : ℤ)^2)
    (cs : ∀ j, ∑ i, C i j = ∑ i, (colRank i j : ℤ))
    (csq : ∀ j, ∑ i, (C i j)^2 = ∑ i, (colRank i j : ℤ)^2)
    (cell : ∀ i j, R i j + C i j = (rowRank i j : ℤ) + colRank i j) :
    ∀ i j, R i j = rowRank i j := by
  let d := fun i j => R i j - (rowRank i j : ℤ)
  have dz (i) : ∑ j, d i j = 0 := by simp [d,sum_sub_distrib,rs]
  have dc (i j) : d i j = (colRank i j : ℤ) - C i j := by dsimp [d]; linarith [cell i j]
  have cz (j) : ∑ i, d i j = 0 := by simp only [dc,sum_sub_distrib,cs,sub_self]
  have weights : ∑ i, ∑ j, (offset r j - i.val) * d i j = 0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,dz,mul_zero,sub_zero]
    rw [sum_comm]
    simp [← mul_sum,cz]
  have squares (i j) : (d i j)^2 =
      2 * ((offset r j - i.val) * d i j) -
      r * ((R i j)^2 - (rowRank i j : ℤ)^2) +
      (r+1 : ℤ) * ((C i j)^2 - (colRank i j : ℤ)^2) := by
    rw [← potential, show R i j = rowRank i j + d i j by dsimp [d]; ring,
      show C i j = colRank i j - d i j by rw [dc]; ring]
    ring
  have colzero : ∑ i, ∑ j, ((C i j)^2 - (colRank i j : ℤ)^2) = 0 := by
    rw [sum_comm]; simp [sum_sub_distrib,csq]
  have zero : ∑ i, ∑ j, (d i j)^2 = 0 := by
    simp only [squares,sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp only [rsq,sub_self,Finset.sum_const_zero,mul_zero,sub_zero]
    have w := weights
    have z := colzero
    simp only [sum_sub_distrib] at z
    rw [w,z]; ring
  have nonneg (i) : 0 ≤ ∑ j, (d i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro i j
  have rz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp zero i (mem_univ i)
  have sq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d i j))).mp rz j (mem_univ j)
  change R i j = _
  have : d i j = 0 := by nlinarith
  exact sub_eq_zero.mp this

end MathPapers.Combinatorics.JanssenRectangle
