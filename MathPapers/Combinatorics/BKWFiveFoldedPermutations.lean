import MathPapers.Combinatorics.BKWFiveFoldedTerms

/-! The two permutations at a contributing monomial are uniquely paired.
After fixing the row values 5 and 4, every such row contributes with positive sign. -/
namespace MathPapers.Combinatorics.BKWFiveFoldedPermutations

open Finset MvPolynomial BKWFiveFolded BKWFiveFoldedTerms Equiv

def place : P := (swap 2 5).trans (swap 3 4)

def value : P := (((swap 0 5).trans (swap 0 1)).trans (swap 0 4)).trans (swap 2 3)

def partner (q : P) : P := (place.trans q).trans value

def good (q : P) : Prop := q 0 = 5 ∧ q 1 = 4

theorem powers_iff (q p : P) : powers q p 1 = target ↔
    (q 0).val = 5 ∧ (p 0).val = 1 ∧
    (q 1).val + (p 1).val = 4 ∧ (q 2).val + (p 5).val = 5 ∧
    (q 3).val + (p 4).val = 5 ∧ (q 4).val + (p 3).val = 5 ∧ (q 5).val + (p 2).val = 5 := by
  rw [Finsupp.ext_iff]
  simp [powers,at_row,at_col,target_apply,degreeAt,Fin.forall_fin_succ,Finsupp.single_apply]

theorem good_of_powers (q p : P) (hit : powers q p 1 = target) : good q := by
  obtain ⟨a,b,c,d,e,f,g⟩ := (powers_iff q p).1 hit
  have ha : q 0 = (5:Fin 6) := Fin.ext a
  have small (i : Fin 6) (ne : i≠0) : (q i).val < 5 := by
    have neq : q i ≠ q 0 := q.injective.ne ne
    rw [ha] at neq
    have h := (q i).isLt
    have h' : (q i).val ≠ 5 := fun v => neq (Fin.ext v)
    omega
  have d2 := small 2 (by decide)
  have d3 := small 3 (by decide)
  have d4 := small 4 (by decide)
  have d5 := small 5 (by decide)
  suffices v : (p 1).val = 0 by exact ⟨ha,Fin.ext (by omega)⟩
  obtain ⟨i,hi⟩ := p.surjective 0
  have hz : (p i).val=0 := congrArg Fin.val hi
  fin_cases i <;> first | exact hz | change (p 0).val=0 at hz; omega
                        | change (p 2).val=0 at hz; omega | change (p 3).val=0 at hz; omega
                        | change (p 4).val=0 at hz; omega | change (p 5).val=0 at hz; omega

theorem partner_value {q : P} (ok : good q) (i : Fin 6) (hi : i≠0) (hj : i≠1) :
    (q i).val + (value (q i)).val = 5 := by
  have ne0 := q.injective.ne hi
  have ne1 := q.injective.ne hj
  rw [ok.1] at ne0
  rw [ok.2] at ne1
  generalize q i = k at *
  fin_cases k <;> first | decide | contradiction

theorem partner_powers (q : P) (ok : good q) : powers q (partner q) 1 = target := by
  apply (powers_iff ..).2
  have p0 : (partner q) 0 = 1 := by change value (q 0) = 1; rw [ok.1]; decide
  have p1 : (partner q) 1 = 0 := by change value (q 1) = 0; rw [ok.2]; decide
  refine ⟨congrArg Fin.val ok.1,congrArg Fin.val p0,?_,?_,?_,?_,?_⟩
  · rw [ok.2,p1]; decide
  all_goals apply partner_value ok <;> decide

theorem column_unique {q p p' : P} (h : powers q p 1=target) (h' : powers q p' 1=target) : p=p' := by
  obtain ⟨_,b,c,d,e,f,g⟩ := (powers_iff q p).1 h
  obtain ⟨_,b',c',d',e',f',g'⟩ := (powers_iff q p').1 h'
  ext i
  fin_cases i
  · change (p 0).val=(p' 0).val; omega
  · change (p 1).val=(p' 1).val; omega
  · change (p 2).val=(p' 2).val; omega
  · change (p 3).val=(p' 3).val; omega
  · change (p 4).val=(p' 4).val; omega
  · change (p 5).val=(p' 5).val; omega

theorem partner_sign (q : P) : sign q * sign (partner q) = 1 := by
  have hplace : place.sign = 1 := by simp [place,Equiv.Perm.sign_trans,Equiv.Perm.sign_swap']
  have hvalue : value.sign = 1 := by simp [value,Equiv.Perm.sign_trans,Equiv.Perm.sign_swap']
  have hp : (partner q).sign = q.sign := by simp [partner,Equiv.Perm.sign_trans,hplace,hvalue]
  have sq := congrArg (fun z : ℤˣ => ((z:ℤ):F)) (Int.units_mul_self q.sign)
  unfold sign
  rw [hp]
  simpa only [Units.val_mul, Int.cast_mul,Units.val_one,Int.cast_one] using sq

end MathPapers.Combinatorics.BKWFiveFoldedPermutations
