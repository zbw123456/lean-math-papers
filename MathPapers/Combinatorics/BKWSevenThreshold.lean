import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt

/-! Table I and the inclusive rational threshold in BKW, Section 5.
The row at zero is only the initial state of the enumeration. -/
namespace MathPapers.Combinatorics.BKWSevenThreshold

def row : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | p+1 => let (q,r) := row p
           if r < q then (q,r+1) else (q+1,1)

def q (p : ℕ) := (row p).1
def r (p : ℕ) := (row p).2

theorem row_spec (p : ℕ) : 1 ≤ q p ∧ r p ≤ q p ∧ p = (q p).choose 2 + r p ∧ (0 < p → 0 < r p) := by
  induction p with
  | zero => decide
  | succ p ih =>
    obtain ⟨hq,hr,he,_⟩ := ih
    change 1 ≤ (row p).1 at hq
    change (row p).2 ≤ (row p).1 at hr
    change p = (row p).1.choose 2 + (row p).2 at he
    cases h : row p with
    | mk a b =>
      rw [h] at hq hr he
      simp only at hq hr he
      by_cases hb : b < a
      · simp [q,r,row,h,hb]; omega
      · simp [q,r,row,h,hb,Nat.choose_succ_succ']; omega

theorem identify {p a b : ℕ} (h : p = a.choose 2+b) (lo : 0 < b) (hi : b ≤ a) :
    q p = a ∧ r p = b := by
  obtain ⟨_,hr,eq,rpos⟩ := row_spec p
  have pos := rpos (by omega)
  have succ (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by simp [Nat.choose_succ_succ',Nat.add_comm]
  have qa : q p = a := by
    rcases lt_trichotomy (q p) a with l|e|g
    · have h' := Nat.choose_le_choose 2 (show q p+1 ≤ a by omega)
      rw [succ] at h'; omega
    · exact e
    · have h' := Nat.choose_le_choose 2 (show a+1 ≤ q p by omega)
      rw [succ] at h'; omega
  rw [qa] at eq
  exact ⟨qa,by omega⟩

/-- The extra alternatives in the total-colouring clause of Theorem 7(b). -/
def totalAllowed (D k p : ℕ) : Prop :=
  (p ≠ 2 ∧ p ≠ 4 ∧ (p ≠ 3 ∨ (k ≠ 1 ∧ k ≠ 2))) ∨ k+p < D

instance (D k p : ℕ) : Decidable (totalAllowed D k p) := by unfold totalAllowed; infer_instance

theorem twice_choose (a : ℕ) : 2*a.choose 2 + a = a*a := by
  induction a with
  | zero => decide
  | succ a ih => simp only [Nat.choose_succ_succ',Nat.choose_one_right]; nlinarith

theorem half_bound {p : ℕ} (hp : 2 ≤ p) :
    2*(q p - 1) ≤ p ∧ (2*(q p - 1) = p ↔ p = 2 ∨ p = 4) := by
  obtain ⟨hq,hr,he,hpos⟩ := row_spec p
  have pos := hpos (by omega)
  have sq := twice_choose (q p)
  rcases Nat.exists_eq_add_of_le hq with ⟨i,hi⟩
  rw [hi] at sq he hr ⊢
  cases i with
  | zero => simp at he hr; omega
  | succ i =>
    cases i with
    | zero => norm_num at he hr ⊢; omega
    | succ i =>
      cases i with
      | zero => norm_num at he hr ⊢; omega
      | succ i =>
        simp only [Nat.add_sub_cancel_left] at *
        have strict : 2 * (1+(i+1+1+1)-1) < p := by
          simp only [Nat.add_sub_cancel_left]; nlinarith [Nat.zero_le (i*i)]
        omega

/-- Number of density units per q vertices, with no division or rounding. -/
def numerator (k p : ℕ) := q p * (q p+k-1) + r p

theorem threshold_triangle {t : ℕ} (ht : 2 ≤ t) :
    q (t.choose 2) = t-1 ∧ r (t.choose 2) = t-1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  apply identify _ (by omega) (by omega)
  have : 2+a = (1+a)+1 := by omega
  rw [this, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

/-- The least integer at least 2 + sqrt(16 - 6χ), for c = -χ ≥ 0. -/
def surfaceT (c : ℕ) := (15+6*c).sqrt + 3

theorem surfaceT_spec (c : ℕ) :
    6 ≤ surfaceT c ∧ (surfaceT c-2)^2 ≥ 16+6*c ∧ (surfaceT c-3)^2 < 16+6*c := by
  have a := Nat.sqrt_le' (15+6*c)
  have b := Nat.lt_succ_sqrt' (15+6*c)
  have three : 3 ≤ (15+6*c).sqrt := (Nat.le_sqrt.mpr (by nlinarith))
  simp [surfaceT]; constructor <;> first | omega | constructor <;> nlinarith

end MathPapers.Combinatorics.BKWSevenThreshold
