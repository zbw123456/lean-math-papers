import MathPapers.Combinatorics.BKWSevenThreshold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Equations (10)–(11) with denominators cleared. The pointwise
degree inequality can be summed directly over vertices, with no division. -/
namespace MathPapers.Combinatorics.BKWSevenWeights
open Finset BKWSevenThreshold

def weighted (q r : ℕ) (f : ℕ → ℕ) := q*(∑ j ∈ range (q-1), f j) + r*f (q-1)

theorem low_sum (k z l : ℕ) :
    (∑ j ∈ range l, if z ≤ k+j then 1 else 0) = l-(z-k) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ,ih]; split <;> omega

theorem high_sum (i l : ℕ) : (∑ j ∈ range l, (j-i)) = (l-i).choose 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    by_cases h : i ≤ l
    · have h' : l+1-i=(l-i)+1 := by omega
      rw [h',Nat.choose_succ_succ',Nat.choose_one_right,Nat.add_comm]
    · have a : l-i=0 := by omega
      have b : l+1-i=0 := by omega
      simp [a,b]

theorem high_coefficient {p i : ℕ} (hp : 2 ≤ p) (inside : i+2 ≤ q p) :
    q p * (q p-1-i).choose 2 + r p*(q p-1-i) + q p*(q p-1)+r p ≤ q p*(p-i) := by
  let Q := q p
  let R := r p
  obtain ⟨_,hr,eq,pos⟩ := row_spec p
  have bound := (half_bound hp).1
  change i+2 ≤ Q at inside
  change 2*(Q-1) ≤ p at bound
  change p=Q.choose 2+R at eq
  have rpos : 1 ≤ R := pos (by omega)
  change Q*(Q-1-i).choose 2+R*(Q-1-i)+Q*(Q-1)+R ≤ Q*(p-i)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le inside
  have a : Q-1-i=b+1 := by omega
  have c : Q-1=i+b+1 := by omega
  have e : p-i+i=p := by omega
  have step := twice_choose (b+1)
  have tri := twice_choose Q
  have mul := congrArg (fun x : ℕ => Q*x) tri
  have mul2 := congrArg (fun x : ℕ => Q*x) step
  dsimp only at mul mul2
  rw [a,c]
  have budget : i*Q ≤ i*Q*(i+2*b) := by
    by_cases zero : i=0
    · simp [zero]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  rw [hb] at mul mul2 budget ⊢
  have pp := congrArg (fun a : ℕ => (i+2+b)*a) eq
  dsimp at pp
  rw [hb] at pp
  have pi := congrArg (fun a : ℕ => (i+2+b)*a) e
  dsimp only at pi
  nlinarith only [mul,mul2,pp,pi,budget,Nat.zero_le (i*R)]

theorem pointwise {p D k z : ℕ} (hp : 2 ≤ p) (big : k+p ≤ D) (lo : k ≤ z) (hi : z ≤ D) :
    weighted (q p) (r p) (fun j => z+j-D) + numerator k p ≤
      q p*z + weighted (q p) (r p) (fun j => if z ≤ k+j then 1 else 0) := by
  let Q := q p
  let R := r p
  have qpos : 1 ≤ Q := (row_spec p).1
  have rle : R ≤ Q := (row_spec p).2.1
  let i := D-z
  have cut (j : ℕ) : z+j-D = j-i := by dsimp [i]; omega
  have olen : q p+k-1 = k+(Q-1) := by change Q+k-1 = _; omega
  simp only [weighted,cut,high_sum,low_sum,numerator,olen]
  change Q*(Q-1-i).choose 2 + R*(Q-1-i) + (Q*(k+(Q-1))+R) ≤
    Q*z + (Q*((Q-1)-(z-k)) + R*(if z ≤ k+(Q-1) then 1 else 0))
  by_cases near : i+2 ≤ Q
  · have h := high_coefficient hp near
    change Q*(Q-1-i).choose 2+R*(Q-1-i)+Q*(Q-1)+R ≤ Q*(p-i) at h
    have lim : k+(p-i) ≤ z := by dsimp [i]; omega
    nlinarith only [h,Nat.mul_le_mul_left Q lim,Nat.zero_le (Q*(Q-1-(z-k))+R*(if z ≤ k+(Q-1) then 1 else 0))]
  · have no : Q-1-i=0 := by omega
    rw [no]; simp only [Nat.choose_zero_succ,Nat.mul_zero,Nat.zero_add]
    split
    · rename_i h
      have bal : z+(Q-1-(z-k))=k+(Q-1) := by omega
      nlinarith only [congrArg (fun x : ℕ => Q*x) bal]
    · rename_i h
      have h' : k+(Q-1)+1 ≤ z := by omega
      nlinarith only [Nat.mul_le_mul_left Q h',rle,Nat.zero_le (Q*(Q-1-(z-k)))]

end MathPapers.Combinatorics.BKWSevenWeights
