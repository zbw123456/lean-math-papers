import MathPapers.Combinatorics.CGMNShortDensity

/-! A density test for the triangular outdegrees of CGMN Proposition 12.
Its first consequence allows any t-1 short cells, even in one row. -/
namespace MathPapers.Combinatorics.CGMNDensityProfile
open Finset CGMNShortRows CGMNColumnSelection CGMNShortDensity
variable {a t : ℕ}

theorem slopes {a t h k : ℕ} (ht : a≤t) (hk : k≤a) (hh : h≤k) :
    (a-k)*(t-h) ≤ (a-h)*(t-k) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show h+i+j-(h+i)=j by omega,show h+i+j+l-h=i+j+l by omega,
      show h+i+j-h=i+j by omega,show h+i+j+l-(h+i)=j+l by omega]
  nlinarith

theorem prefix_room {u s h k a t : ℕ} (ht : a<t) (hk : k<a) (hh : h≤k)
    (avg : a*u≤(a-k)*s) (dense : (a-h)*s<a*(t-h)) : u+k+1≤t := by
  by_contra! bad
  have large : t-k≤u := by omega
  have start := Nat.mul_le_mul_left (a-h) ((Nat.mul_le_mul_left a large).trans avg)
  have strict := Nat.mul_lt_mul_of_pos_left dense (show 0<a-k by omega)
  have last := Nat.mul_le_mul_left a (slopes ht.le hk.le hh)
  have fail : (a-k)*(a*(t-h)) ≤ (a-h)*(a*(t-k)) := by
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using last
  have step : (a-h)*((a-k)*s) < (a-k)*(a*(t-h)) := by
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using strict
  omega

theorem common_sub (G : Fin a → Finset (Fin t)) (p : Equiv.Perm (Fin a)) (k : Fin a) :
    common G ⊆ eligible (G ∘ p) k :=
  fun _ hj => mem_filter.mpr ⟨mem_univ _,fun i _ => (mem_filter.mp hj).2 (p i)⟩

theorem sorted_checks (G : Fin a → Finset (Fin t)) (ht : a<t) (h : ℕ)
    (available : h≤(common G).card)
    (dense : a≤h ∨ (a-h)*shortCount G<a*(t-h)) :
    ∀ k : Fin a,k.val+1≤(eligible (G ∘ sorted (missing G)) k).card := by
  intro k
  by_cases small : k.val<h
  · exact (Nat.succ_le_of_lt small).trans (available.trans (card_le_card (common_sub ..)))
  apply (union_test _ k).2
  exact prefix_room ht k.isLt (by omega) (sorted_prefix G k) (dense.resolve_left (by omega))

theorem total_checks (G : Fin a → Finset (Fin t)) (ht : a<t) (small : shortCount G<t) :
    ∀ k : Fin a,k.val+1≤(eligible (G ∘ sorted (missing G)) k).card := by
  apply sorted_checks G ht 0 (Nat.zero_le _)
  by_cases zero : a=0
  · exact Or.inl zero.le
  · exact Or.inr (by simpa only [Nat.sub_zero] using Nat.mul_lt_mul_of_pos_left small (Nat.pos_of_ne_zero zero))

end MathPapers.Combinatorics.CGMNDensityProfile
