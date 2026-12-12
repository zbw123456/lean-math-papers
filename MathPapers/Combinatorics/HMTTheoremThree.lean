import MathPapers.Combinatorics.HMTBadFamilies
import MathPapers.Combinatorics.HMTRecurrenceConstruction

/-! Hanson–MacGillivray–Toft Theorem 3 and attainment of the original minimum order. -/
namespace MathPapers.Combinatorics.HMTTheoremThree
open Finset HMTPartitionLayers HMTMinimalPalette HMTTheoremTwo HMTBadFamilies HMTRecurrenceRows HMTRecurrenceConstruction
variable {n t : ℕ}

theorem order_step (h : familyOrder n t) : familyOrder ((t+2)*n+2^(t+2)) (t+2) := by
  obtain ⟨a,b,rfl,L,R,size,fail⟩ := h
  refine ⟨_,_,?_,rows (t+1) true L,rows (t+1) false R,sizes L R size,non_hits _ L R fail⟩
  rw [show 2^(t+2)=2^(t+1)*2 from pow_succ ..]
  ring

theorem bad_step (h : badOrder n t) : badOrder ((t+2)*n+2^(t+2)) (t+2) := to_graph (order_step (from_graph h))

theorem zero_base : familyOrder 1 0 := by
  refine ⟨1,0,rfl,fun _ => ∅,fun _ => ∅,⟨by decide,by decide⟩,?_⟩
  rintro ⟨_,h,_⟩
  simpa using h 0

theorem one_base : familyOrder 2 1 := by
  refine ⟨1,1,rfl,fun _ => {0},fun _ => {0},⟨by decide,by decide⟩,?_⟩
  rintro ⟨A,h,j⟩
  have yes : 0 ∈ A := by simpa using h 0
  have no : 0 ∉ A := by simpa using j 0
  exact no yes

theorem exists_bad (k : ℕ) : ∃ n, badOrder n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨1,to_graph zero_base⟩
    | 1 => exact ⟨2,to_graph one_base⟩
    | t+2 =>
      obtain ⟨n,h⟩ := ih t (by omega)
      exact ⟨_,bad_step h⟩

noncomputable def leastOrder (k : ℕ) : ℕ := sInf {n | badOrder n k}

theorem attained (k : ℕ) : badOrder (leastOrder k) k := Nat.sInf_mem (exists_bad k)

theorem minimum {k} (h : badOrder n k) : leastOrder k ≤ n := Nat.sInf_le h

theorem least_spec (k) : IsLeast {n | badOrder n k} (leastOrder k) := ⟨attained k,fun _ h => minimum h⟩

theorem least_assignment (k) : familyOrder (leastOrder k) k := from_graph (attained k)

theorem theorem_3 (k : ℕ) (hk : 3≤k) : leastOrder k ≤ k*leastOrder (k-2)+2^k := by
  have witness := order_step (least_assignment (k-2))
  have restore : k-2+2=k := by omega
  rw [restore] at witness
  exact minimum (to_graph witness)

theorem least_three : leastOrder 3 = 14 := (least_spec 3).unique theorem_2

end MathPapers.Combinatorics.HMTTheoremThree
