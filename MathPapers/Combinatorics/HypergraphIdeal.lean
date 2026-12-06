import MathPapers.Combinatorics.GridIdeal
import Mathlib.Tactic.Ring

open MvPolynomial MathPapers.Combinatorics.AlonGrid

namespace MathPapers.Combinatorics.AlonHypergraph

variable {V : Type*}

def TwoColorable (H : Finset (Finset V)) : Prop :=
  ∃ c : V → Bool, ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

def signColor (b : Bool) : ℚ := if b then 1 else -1

noncomputable def hyperPolynomial (H : Finset (Finset V)) : MvPolynomial V ℚ :=
  ∏ e ∈ H, ((∑ v ∈ e, X v)^2 - 9)

theorem triple_factor_ne_zero (c : V → Bool) (e : Finset V) (h : e.card = 3) :
    (∑ v ∈ e, signColor (c v))^2 - 9 ≠ 0 ↔ ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    Finset.sum_insert (show i ∉ ({j,k} : Finset V) by simp [hij, hik]),
    Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [hjk]), Finset.sum_singleton]
  cases hi : c i <;> cases hj : c j <;> cases hk : c k <;>
    norm_num [signColor, hi, hj, hk, exists_or, or_and_right]

theorem eval_hyperPolynomial (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = 3) (c : V → Bool) :
    eval (fun v => signColor (c v)) (hyperPolynomial H) ≠ 0 ↔
      ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  simp only [hyperPolynomial, eval_prod, map_sub, map_pow, eval_sum, eval_X, map_ofNat,
    Finset.prod_ne_zero_iff]
  exact forall_congr' fun e => forall_congr' fun he => triple_factor_ne_zero c e (h e he)

theorem sign_grid_ideal :
    gridIdeal (fun _ : V => ({-1, 1} : Finset ℚ)) =
      Ideal.span (Set.range fun i : V => (X i ^ 2 - 1 : MvPolynomial V ℚ)) := by
  unfold gridIdeal
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  rw [Finset.prod_insert (by norm_num : (-1 : ℚ) ∉ ({1} : Finset ℚ)), Finset.prod_singleton]
  simp only [map_neg, map_one]
  ring

/-- Alon (1999), Proposition 9.5, over the rationals. -/
theorem proposition_9_5 [Finite V] (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = 3) :
    ¬ TwoColorable H ↔ hyperPolynomial H ∈
      Ideal.span (Set.range fun v : V => (X v ^ 2 - 1 : MvPolynomial V ℚ)) := by
  classical
  rw [← sign_grid_ideal, mem_gridIdeal_iff]
  constructor
  · intro hnot x hx
    by_contra hne
    let c (v : V) : Bool := decide (x v = 1)
    have hs : (fun v => signColor (c v)) = x := by
      funext v
      rcases (show x v = -1 ∨ x v = 1 by simpa using hx v) with hv | hv <;> norm_num [c, signColor, hv]
    exact hnot ⟨c, (eval_hyperPolynomial H h c).mp (hs.symm ▸ hne)⟩
  · rintro hv ⟨c, hc⟩
    exact (eval_hyperPolynomial H h c).mpr hc (hv _ (fun v => by cases hcv : c v <;> simp [signColor]))

end MathPapers.Combinatorics.AlonHypergraph
