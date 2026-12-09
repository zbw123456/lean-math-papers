import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import MathPapers.Combinatorics.BKWSevenState
import MathPapers.Combinatorics.BKWSevenThreshold

/-! Hereditary average degree, with every parallel edge counted and isolated
vertices removed only for the purpose of maximizing the quotient. -/
namespace MathPapers.Combinatorics.BKWSevenDensity
open BKWCut BKWSevenState Finset
variable {n m : ℕ}

def madLE (G : Multi n m) (num den : ℕ) :=
  ∀ A : Finset (Fin m), 2*A.card*den ≤ num*(support G A).card

def madLT (G : Multi n m) (k : ℕ) :=
  ∀ A : Finset (Fin m), A.Nonempty → 2*A.card < k*(support G A).card

theorem endpoints (G : Multi n m) (e) : univ.filter (fun v => incident G v e) = {G.first.get e,G.second.get e} := by
  ext; simp [incident]

theorem handshake (G : Multi n m) (A : Finset (Fin m)) :
    ∑ v ∈ support G A, degree G A v = 2*A.card := by
  have full : ∑ v : Fin n, degree G A v = 2*A.card := by
    simp only [degree,incidentRows,card_filter]
    rw [sum_comm]
    have two (e : Fin m) : (∑ v : Fin n, if incident G v e then 1 else 0) = 2 := by
      rw [← card_filter, endpoints]; simp [G.distinct e]
    simp [two,Nat.mul_comm]
  rw [← full]
  apply sum_subset (subset_univ _)
  intro x _ no
  simp [support] at no
  exact no

theorem mad_degenerate (G : Multi n m) (k : ℕ) (h : madLT G (k+1)) : degenerate G k := by
  intro A ne
  by_contra! fail
  have all : (support G A).card*(k+1) ≤ ∑ v ∈ support G A, degree G A v := by
    simpa using sum_le_sum (s := support G A) (f := fun _ => k+1) (g := degree G A)
      (fun x hx => fail x (by simpa [support] using hx))
  rw [handshake,Nat.mul_comm] at all
  exact (not_lt_of_ge all) (h A ne)

theorem hereditary_ratio (G : Multi n m) {a b d : ℕ} (H : madLE G a b) {s : ℕ}
    (scale : a*d ≤ s*b) (pos : 0 < b) : madLE G s d := by
  intro A
  have h := H A
  have ha := Nat.mul_le_mul_right d h
  have hb := Nat.mul_le_mul_right (support G A).card scale
  apply Nat.le_of_mul_le_mul_right (c := b) _ pos
  nlinarith only [ha,hb]

/-- Euler's inequality in a subgraph carrying a facial count. -/
theorem euler_girth {v e f g : ℕ} (hg : 2 ≤ g) (euler : e ≤ v+f) (faces : g*f ≤ 2*e) :
    2*e*(g-2) ≤ 2*g*v := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  have mul := Nat.mul_le_mul_left (2+a) euler
  simp only [Nat.add_sub_cancel_left]
  nlinarith

/-- A low-order simple subgraph is bounded by v-1. On a larger one use (12).
The natural parameter c is minus the Euler characteristic. -/
theorem euler_negative {v e c : ℕ} (simple : 2*e ≤ v*(v-1))
    (euler : 2*e ≤ 6*v + 6*c) :
    2*e ≤ BKWSevenThreshold.surfaceT c*v := by
  let t := BKWSevenThreshold.surfaceT c
  obtain ⟨six,sq,_⟩ := BKWSevenThreshold.surfaceT_spec c
  change 6 ≤ t at six
  change 16+6*c ≤ (t-2)^2 at sq
  change 2*e ≤ t*v
  by_cases small : v ≤ t+1
  · exact simple.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  · have vbig : t+2 ≤ v := by omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le six
    rw [hi] at sq vbig ⊢
    have eq : 6+i-2=4+i := by omega
    rw [eq] at sq
    nlinarith [Nat.mul_le_mul_left i vbig]

end MathPapers.Combinatorics.BKWSevenDensity
