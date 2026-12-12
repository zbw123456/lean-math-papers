import MathPapers.Combinatorics.BKWPrimeFoldedRanks
import Mathlib.Data.ZMod.Basic

/-! The ordinary offsets enumerate exactly the nonzero cyclic differences.
Reversing the row and column viewpoints sends an index to its reversal.
The sign of this reversal cancels the value permutation in the folded term. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedOffsets

open Equiv BKWPrimeFoldedRanks

def cyclicOffset {n : ℕ} (i : Fin n) : ZMod (n+1) := ZMod.finEquiv (n+1) i.succ

theorem offset_ne_zero {n : ℕ} (i : Fin n) : cyclicOffset i≠0 := by
  intro h
  exact i.succ_ne_zero ((ZMod.finEquiv (n+1)).injective (h.trans (map_zero _).symm))

theorem offsets_once {n : ℕ} (x : ZMod (n+1)) (h : x≠0) : ∃! i : Fin n, cyclicOffset i=x := by
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv (n+1)).surjective x
  have ne : j≠0 := by
    intro eq
    apply h
    rw [eq,map_zero]
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
  exact ⟨k,rfl,fun _ e => Fin.succ_inj.mp ((ZMod.finEquiv (n+1)).injective e)⟩

theorem negate_offset {n : ℕ} (i : Fin n) : cyclicOffset i.rev = - cyclicOffset i := by
  rw [cyclicOffset,cyclicOffset,←map_neg]
  apply congrArg
  apply Fin.ext
  change n-(i.val+1)+1=(n+1-(i.val+1))%(n+1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def turn (n : ℕ) : P n := Equiv.addRight (1 : Fin (n+2))

theorem twice_value (n : ℕ) :
    value n = (((turn n).trans (turn n)).trans (place Fin.revPerm)) := by
  apply Equiv.ext
  intro x
  change value n x = place Fin.revPerm (x+1+1)
  by_cases small : x.val<n
  · let i : Fin n := ⟨x.val,small⟩
    have advance : x+1+1=i.succ.succ := by
      apply Fin.ext
      change ((x.val+1)%(n+2)+1)%(n+2) = x.val+1+1
      rw [Nat.mod_eq_of_lt (show x.val+1<n+2 by omega),Nat.mod_eq_of_lt (show x.val+1+1<n+2 by omega)]
    rw [advance]
    change value n x = lift (lift Fin.revPerm) i.succ.succ
    rw [lift_succ,lift_succ]
    apply Fin.ext
    have hv := value_at_small x small
    change (value n x).val = (n-(x.val+1))+1+1
    omega
  · by_cases second : x.val=n
    · have advance : x+1+1=0 := by
        apply Fin.ext
        change ((x.val+1)%(n+2)+1)%(n+2) = 0
        rw [second,Nat.mod_eq_of_lt (show n+1<n+2 by omega),Nat.mod_self]
      rw [advance,value_at_second x second]
      exact (lift_zero _).symm
    · have top : x.val=n+1 := by have bound := x.isLt; omega
      have advance : x+1+1=1 := by
        apply Fin.ext
        change ((x.val+1)%(n+2)+1)%(n+2) = 1
        rw [top,Nat.mod_self,Nat.mod_eq_of_lt (by omega)]
      rw [advance,value_at_top x top]
      change (1:Fin (n+2))=lift (lift Fin.revPerm) (0 : Fin (n+1)).succ
      rw [lift_succ,lift_zero]
      rfl

theorem canonical_sign (n : ℕ) : (value n).sign * (place (Fin.revPerm (n:=n))).sign = 1 := by
  rw [twice_value,Perm.sign_trans,Perm.sign_trans,Int.units_mul_self,mul_one,Int.units_mul_self]

end MathPapers.Combinatorics.BKWPrimeFoldedOffsets
