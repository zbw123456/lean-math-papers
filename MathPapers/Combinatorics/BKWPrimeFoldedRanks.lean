import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-! Classify the surviving pair of rank permutations on a row and a column.
There are n ordinary offsets, one diagonal offset, and one shore vertex in
each extended star. The algebra is applied with n+1 prime. -/
namespace MathPapers.Combinatorics.BKWPrimeFoldedRanks

open Equiv

abbrev P (n : ℕ) := Perm (Fin (n+2))

def lift {n : ℕ} (f : Perm (Fin n)) : Perm (Fin (n+1)) := Perm.decomposeFin.symm (0,f)

theorem lift_zero {n : ℕ} (f : Perm (Fin n)) : lift f 0=0 := by simp [lift]

theorem lift_succ {n : ℕ} (f : Perm (Fin n)) (i : Fin n) : lift f i.succ=(f i).succ := by
  simp [lift,Perm.decomposeFin_symm_apply_succ]

def place {n : ℕ} (f : Perm (Fin n)) : P n := lift (lift f)

def value (n : ℕ) : P n := (Fin.revPerm (n:=n+2)).trans (swap 0 1)

def partner {n : ℕ} (f : Perm (Fin n)) (q : P n) : P n := ((place f).trans q).trans (value n)

def good {n : ℕ} (q : P n) : Prop := (q 0).val = n+1 ∧ (q 1).val = n

def compatible {n : ℕ} (f : Perm (Fin n)) (q r : P n) : Prop :=
  (q 0).val=n+1 ∧ (r 0).val=1 ∧ (q 1).val+(r 1).val=n ∧
    ∀ i : Fin n, (q (f i).succ.succ).val + (r i.succ.succ).val=n+1

theorem good_of_compatible {n : ℕ} {f : Perm (Fin n)} {q r : P n} (hit : compatible f q r) : good q := by
  obtain ⟨a,b,c,rest⟩ := hit
  have zero_position (i : Fin (n+2)) : r i=0 → i=1 := by
    refine Fin.cases (fun eq => ?_) (fun j => ?_) i
    · have h : (r 0).val=0 := congrArg Fin.val eq
      omega
    · refine Fin.cases (fun _ => rfl) (fun k eq => ?_) j
      have h : (r k.succ.succ).val=0 := congrArg Fin.val eq
      have e := rest k
      have same : q (f k).succ.succ = q 0 := Fin.ext (by omega)
      exact ((Fin.succ_ne_zero _) (q.injective same)).elim
  obtain ⟨i,hi⟩ := r.surjective 0
  obtain rfl := zero_position i hi
  have h : (r 1).val=0 := congrArg Fin.val hi
  exact ⟨a,by omega⟩

theorem value_at_top {n : ℕ} (x : Fin (n+2)) (h : x.val=n+1) : value n x=1 := by
  have rev : x.rev=0 := Fin.ext (by change n+2-(x.val+1)=0; omega)
  change swap 0 1 x.rev=1
  rw [rev,swap_apply_left]

theorem value_at_second {n : ℕ} (x : Fin (n+2)) (h : x.val=n) : value n x=0 := by
  have rev : x.rev=1 := Fin.ext (by change n+2-(x.val+1)=1; omega)
  change swap 0 1 x.rev=0
  rw [rev,swap_apply_right]

theorem value_at_small {n : ℕ} (x : Fin (n+2)) (h : x.val<n) : x.val + (value n x).val=n+1 := by
  have lo : x.rev≠0 := by intro e; have a := congrArg Fin.val e; change n+2-(x.val+1)=0 at a; omega
  have hi : x.rev≠1 := by intro e; have a := congrArg Fin.val e; change n+2-(x.val+1)=1 at a; omega
  change x.val + (swap 0 1 x.rev).val = n+1
  rw [swap_apply_of_ne_of_ne lo hi]
  change x.val + (n+2-(x.val+1))=n+1
  omega

theorem partner_compatible {n : ℕ} (f : Perm (Fin n)) (q : P n) (ok : good q) : compatible f q (partner f q) := by
  obtain ⟨a,b⟩ := ok
  have p0 : partner f q 0 = 1 := by simpa [partner,place,lift_zero] using value_at_top (q 0) a
  have p1 : partner f q 1 = 0 := by
    change value n (q (lift (lift f) (0 : Fin (n+1)).succ))=0
    rw [lift_succ,lift_zero]
    exact value_at_second (q 1) b
  refine ⟨a,congrArg Fin.val p0,?_,?_⟩
  · rw [p1,b]; simp
  intro i
  change (q (f i).succ.succ).val + (value n (q (lift (lift f) i.succ.succ))).val = n+1
  rw [lift_succ,lift_succ]
  apply value_at_small
  have neq₀ : (f i).succ.succ≠(0:Fin (n+2)) := Fin.succ_ne_zero _
  have neq₁ : (f i).succ.succ≠(1:Fin (n+2)) := by
    change (f i).succ.succ≠(0 : Fin (n+1)).succ
    exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
  have ni : (q (f i).succ.succ).val≠(q 0).val := fun e => neq₀ (q.injective (Fin.ext e))
  have nj : (q (f i).succ.succ).val≠(q 1).val := fun e => neq₁ (q.injective (Fin.ext e))
  have h := (q (f i).succ.succ).isLt
  omega

theorem column_unique {n : ℕ} {f : Perm (Fin n)} {q r u : P n}
    (a : compatible f q r) (b : compatible f q u) : r=u := by
  obtain ⟨_,x,y,z⟩ := a
  obtain ⟨_,xx,yy,zz⟩ := b
  apply Equiv.ext
  intro i
  refine Fin.cases (Fin.ext (x.trans xx.symm)) (fun j => ?_) i
  refine Fin.cases (Fin.ext (show (r 1).val=(u 1).val by omega)) (fun k => ?_) j
  exact Fin.ext ((Nat.add_left_cancel ((z k).trans (zz k).symm)))

end MathPapers.Combinatorics.BKWPrimeFoldedRanks
