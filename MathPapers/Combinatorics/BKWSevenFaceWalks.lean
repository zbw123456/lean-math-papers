import MathPapers.Combinatorics.BKWSevenSurface

/-! Build the incidence certificate from cyclic face walks. Each edge has two
sides; their directions can be chosen independently, including on a
nonorientable surface. The two sides of a bridge may belong to one face. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenFaceWalks
open Finset Matrix BKWCut BKWSevenEuler BKWSevenIncidence BKWSevenGirth
variable {n m f : ℕ}

abbrev Side (m : ℕ) := Fin m × Bool

def tail (G : Multi n m) (rev : Side m → Bool) (a : Side m) := if rev a then G.second.get a.1 else G.first.get a.1
def head (G : Multi n m) (rev : Side m → Bool) (a : Side m) := if rev a then G.first.get a.1 else G.second.get a.1

structure WalkMap (G : Multi n m) (f : ℕ) (χ : ℤ) where
  region : Side m → Fin f
  rev : Side m → Bool
  next : Equiv.Perm (Side m)
  same : ∀ a, region (next a) = region a
  joins : ∀ a, tail G rev (next a) = head G rev a
  connected : Subsingleton (Region G.first.get G.second.get)
  dualConnected : Subsingleton (Region (fun e => region (e,false)) (fun e => region (e,true)))
  euler : χ + m ≤ (n : ℤ)+f

def weight {G : Multi n m} {χ} (d : WalkMap G f χ) (i : Fin f) (x : Fin n) (a : Side m) (v : Fin n) : K :=
  if d.region a=i ∧ v=x then 1 else 0

theorem flip_sign (x : K) : -x=x := by rcases binary x with rfl|rfl <;> decide

theorem walk_closed {G : Multi n m} {χ} (d : WalkMap G f χ) :
    inc (fun e => d.region (e,false)) (fun e => d.region (e,true)) * (inc G.first.get G.second.get).transpose=0 := by
  ext i x
  let w := weight d i x
  have one (a : Side m) :
      (if d.region a=i then 1 else 0 : K)*inc G.first.get G.second.get x a.1 =
      w a (tail G d.rev a)-w a (head G d.rev a) := by
    by_cases h : d.region a=i
    · simp [w,weight,tail,head,h,inc]
      cases d.rev a <;> simp [sub_eq_add_neg,flip_sign,add_comm]
    · simp [w,weight,h]
  have sum := Equiv.sum_comp d.next (fun a => w a (tail G d.rev a))
  have same (a) : w (d.next a) (tail G d.rev (d.next a)) = w a (head G d.rev a) := by simp [w,weight,d.same,d.joins]
  simp only [same] at sum
  change (∑ e, ((if d.region (e,false)=i then 1 else 0 : K)-(if d.region (e,true)=i then 1 else 0))*inc G.first.get G.second.get x e)=0
  calc
    _ = ∑ a : Side m, (w a (tail G d.rev a)-w a (head G d.rev a)) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro e _
      simp only [Fintype.sum_bool,sub_mul,←one,sub_eq_add_neg,flip_sign]
      rw [add_mul]; ac_rfl
    _ = 0 := by rw [sum_sub_distrib,sum,sub_self]

def cells {G : Multi n m} {χ} (d : WalkMap G f χ) : CellMap G f χ :=
  ⟨_,_,d.connected,d.dualConnected,walk_closed d,d.euler⟩

end MathPapers.Combinatorics.BKWSevenFaceWalks
