import MathPapers.Combinatorics.BKWPrimeFoldedOffsets
import MathPapers.Combinatorics.BKWPrimeFoldedCount

/-! Integer binomial slices of the two-star coefficient. The index s records
how many cross factors use the left-shore variable. For s≤n, the compatible
row has the two consecutive ranks n+1-s and n-s at its first two positions. -/
namespace MathPapers.Combinatorics.BKWIntegerFoldedRanks

open Equiv Finset BKWPrimeFoldedRanks BKWPrimeFoldedOffsets

def goodAt {n : ℕ} (s : Fin (n+1)) (q : P n) : Prop :=
  q 0=s.rev.succ ∧ q 1=s.rev.castSucc

def compatibleAt {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) (q r : P n) : Prop :=
  (q 0).val+s.val=n+1 ∧ (r 0).val+(n+1-s.val)=n+2 ∧
  (q 1).val+(r 1).val=n ∧ ∀ i : Fin n, (q (f i).succ.succ).val + (r i.succ.succ).val=n+1

def valueAt {n : ℕ} (s : Fin (n+1)) : P n := Fin.revPerm.trans (swap s.castSucc s.succ)

def partnerAt {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) (q : P n) : P n :=
  ((place f).trans q).trans (valueAt s)

theorem forced {n : ℕ} {s : Fin (n+1)} {f : Equiv.Perm (Fin n)} {q r : P n}
    (h : compatibleAt s f q r) : goodAt s q := by
  obtain ⟨a,b,c,rest⟩ := h
  have first : q 0=s.rev.succ := Fin.ext (by change (q 0).val = n+1-(s.val+1)+1; omega)
  have column (i : Fin (n+2)) : r i=s.castSucc → i=1 := by
    refine Fin.cases (fun e => ?_) (fun j => ?_) i
    · have eq : (r 0).val=s.val := congrArg Fin.val e
      omega
    · refine Fin.cases (fun _ => rfl) (fun k e => ?_) j
      have eq : (r k.succ.succ).val=s.val := congrArg Fin.val e
      have z := rest k
      have same : q (f k).succ.succ=q 0 := Fin.ext (by omega)
      exact ((Fin.succ_ne_zero _) (q.injective same)).elim
  obtain ⟨i,hi⟩ := r.surjective s.castSucc
  obtain rfl := column i hi
  have eq : (r 1).val=s.val := congrArg Fin.val hi
  exact ⟨first,Fin.ext (by change (q 1).val=n+1-(s.val+1); omega)⟩

theorem upper_value {n : ℕ} (s : Fin (n+1)) : valueAt s s.rev.succ=s.succ := by
  have rev : s.rev.succ.rev=s.castSucc := by rw [Fin.rev_succ,Fin.rev_rev]
  change swap s.castSucc s.succ s.rev.succ.rev = s.succ
  rw [rev,swap_apply_left]

theorem lower_value {n : ℕ} (s : Fin (n+1)) : valueAt s s.rev.castSucc=s.castSucc := by
  have rev : s.rev.castSucc.rev=s.succ := by rw [Fin.rev_castSucc,Fin.rev_rev]
  change swap s.castSucc s.succ s.rev.castSucc.rev = s.castSucc
  rw [rev,swap_apply_right]

theorem ordinary_value {n : ℕ} (s : Fin (n+1)) (x : Fin (n+2))
    (h : x ≠ s.rev.succ) (g : x ≠ s.rev.castSucc) : x.val+(valueAt s x).val=n+1 := by
  have a : x.rev ≠ s.castSucc := by
    intro e
    apply h
    simpa only [Fin.rev_rev,Fin.rev_castSucc,Fin.rev_succ] using congrArg Fin.rev e
  have b : x.rev ≠ s.succ := by
    intro e
    apply g
    simpa only [Fin.rev_rev,Fin.rev_castSucc,Fin.rev_succ] using congrArg Fin.rev e
  change x.val+(swap s.castSucc s.succ x.rev).val=n+1
  rw [swap_apply_of_ne_of_ne a b]
  change x.val+(n+2-(x.val+1))=n+1
  omega

theorem constructed {n : ℕ} (s : Fin (n+1)) (f : Equiv.Perm (Fin n)) (q : P n) (ok : goodAt s q) :
    compatibleAt s f q (partnerAt s f q) := by
  obtain ⟨a,b⟩ := ok
  have r0 : partnerAt s f q 0=s.succ := by
    simp only [partnerAt,place,Equiv.trans_apply,lift_zero,a,upper_value]
  have r1 : partnerAt s f q 1=s.castSucc := by
    change valueAt s (q (lift (lift f) (0 : Fin (n+1)).succ))=s.castSucc
    rw [lift_succ,lift_zero,show (0:Fin (n+1)).succ=1 by rfl,b,lower_value]
  refine ⟨?_,?_,?_,?_⟩
  · rw [a]; change (n+1-(s.val+1)+1)+s.val=n+1; omega
  · rw [r0]; change s.val+1+(n+1-s.val)=n+2; omega
  · rw [b,r1]; change (n+1-(s.val+1))+s.val=n; omega
  · intro i
    change (q (f i).succ.succ).val+(valueAt s (q (lift (lift f) i.succ.succ))).val=n+1
    rw [lift_succ,lift_succ]
    apply ordinary_value
    · rw [←a]; exact q.injective.ne (Fin.succ_ne_zero _)
    · rw [←b]
      exact q.injective.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))

theorem unique_column {n : ℕ} {s : Fin (n+1)} {f : Equiv.Perm (Fin n)} {q r u : P n}
    (x : compatibleAt s f q r) (y : compatibleAt s f q u) : r=u := by
  obtain ⟨_,b,c,d⟩ := x
  obtain ⟨_,bb,cc,dd⟩ := y
  apply Equiv.ext
  intro i
  refine Fin.cases (Fin.ext (show (r 0).val=(u 0).val by omega)) (fun j => ?_) i
  refine Fin.cases (Fin.ext (show (r 1).val=(u 1).val by omega)) (fun k => ?_) j
  exact Fin.ext (Nat.add_left_cancel ((d k).trans (dd k).symm))

theorem constant_sign {n : ℕ} (s : Fin (n+1)) : (valueAt s).sign=(value n).sign := by
  have ne : s.castSucc≠s.succ := by intro e; have h := congrArg Fin.val e; change s.val=s.val+1 at h; omega
  have dz : (0 : Fin (n+2))≠1 := by intro e; have v := congrArg Fin.val e; exact (by decide : (0:ℕ)≠1) v
  simp [valueAt,value,Equiv.Perm.sign_trans,Equiv.Perm.sign_swap ne,Equiv.Perm.sign_swap dz]

theorem pair_sign {n : ℕ} (s : Fin (n+1)) (f : Perm (Fin n)) (q : P n) :
    q.sign * (partnerAt s f q).sign = (value n).sign * (place f).sign := by
  rw [partnerAt,Perm.sign_trans,Perm.sign_trans,constant_sign]
  calc
    _ = ((value n).sign * (place f).sign) * (q.sign*q.sign) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self,mul_one]

local instance {n : ℕ} (s : Fin (n+1)) (q : P n) : Decidable (goodAt s q) :=
  inferInstanceAs (Decidable (q 0=s.rev.succ ∧ q 1=s.rev.castSucc))

theorem count_slice {n : ℕ} (s : Fin (n+1)) :
    (∑ q : P n, if goodAt s q then (1:ℕ) else 0)=n.factorial := by
  apply BKWPrimeFoldedCount.two_images
  intro eq
  have h := congrArg Fin.val eq
  change s.rev.val+1=s.rev.val at h
  omega

end MathPapers.Combinatorics.BKWIntegerFoldedRanks
