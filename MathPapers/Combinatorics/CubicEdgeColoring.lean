import MathPapers.Combinatorics.CycleTriangleColoring

/-! # Signed edge colorings and the coefficient used in Alon 7.5

Extract the all-twos coefficient by taking a second finite difference in
every variable. For a cubic graph the variables are its edges.
-/

open MvPolynomial
open MathPapers.Combinatorics.AlonTarsi
open MathPapers.Combinatorics.CycleTriangleColoring

namespace MathPapers.Combinatorics.CubicEdgeColoring

variable {V E : Type*}

def colorValue (j : Fin 3) : ℤ := (j.val : ℤ) - 1

def differenceWeight (j : Fin 3) : ℤ := if j = 1 then -2 else 1

theorem difference_moments (d : ℕ) (hd : d ≤ 2) :
    (∑ j : Fin 3, differenceWeight j * colorValue j ^ d) = if d = 2 then 2 else 0 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

noncomputable def centralExponent [Fintype E] : E →₀ ℕ := ∑ e : E, Finsupp.single e 2

theorem centralExponent_apply [Fintype E] (e : E) : centralExponent e = 2 := by
  classical
  simp [centralExponent, Finsupp.finset_sum_apply, Finsupp.single_apply]

variable [Fintype E] [DecidableEq E]

theorem grid_moment (s : E →₀ ℕ) (hs : ∑ e, s e ≤ Fintype.card E * 2) :
    (∑ c : E → Fin 3, (∏ e, differenceWeight (c e)) * ∏ e, colorValue (c e) ^ s e) =
      if s = centralExponent then (2 : ℤ) ^ Fintype.card E else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e j => differenceWeight j * colorValue j ^ s e)]
  by_cases he : s = centralExponent
  · simp [he, centralExponent_apply, difference_moments]
  · rw [if_neg he]
    have small : ∃ e, s e < 2 := by
      by_contra! h
      have big : ∃ e, 2 < s e := by
        by_contra! upper
        exact he (DFunLike.ext _ _ fun e => (Nat.le_antisymm (upper e) (h e)).trans (centralExponent_apply e).symm)
      obtain ⟨e, he'⟩ := big
      have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset E))
        (f := fun _ => 2) (g := fun i => s i) (fun i _ => h i) ⟨e, Finset.mem_univ _, he'⟩
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
      omega
    obtain ⟨e, he'⟩ := small
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [difference_moments _ he'.le, if_neg he'.ne])

/-- Three-point coefficient formula over ℤ, without division by the interpolation denominators. -/
theorem signed_grid_coefficient (p : MvPolynomial E ℤ) (hd : p.totalDegree ≤ Fintype.card E * 2) :
    (∑ c : E → Fin 3, (∏ e, differenceWeight (c e)) * eval (fun e => colorValue (c e)) p) =
      p.coeff centralExponent * 2 ^ Fintype.card E := by
  simp_rw [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  have term (s : E →₀ ℕ) (hm : s ∈ p.support) :
      (∑ c : E → Fin 3, (∏ e, differenceWeight (c e)) * (p.coeff s * ∏ e, colorValue (c e) ^ s e)) =
        p.coeff s * (if s = centralExponent then 2 ^ Fintype.card E else 0) := by
    have h := (le_totalDegree hm).trans hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    simp_rw [mul_left_comm (∏ _, _) (p.coeff s), ← Finset.mul_sum]
    rw [grid_moment _ h]
  rw [Finset.sum_congr rfl term]
  rw [Finset.sum_eq_single centralExponent]
  · simp
  · intro s _ hs
    simp [hs]
  · intro h
    simp [not_mem_support_iff.mp h]

/-- At a cubic vertex, orient the triangle on the three incident edge labels cyclically. -/
def lineOrientation (star : V → Fin 3 → E) (hinj : ∀ v, Function.Injective (star v)) :
    Orientation E (V × Fin 3) where
  tail a := star a.1 a.2
  head a := star a.1 (a.2 + 1)
  loopless a h := (by simp : a.2 ≠ a.2 + 1) (hinj _ h)

def Good (star : V → Fin 3 → E) (c : E → Fin 3) : Prop :=
  ∀ v, Function.Injective (fun j => c (star v j))

variable [Fintype V] [DecidableEq V]

omit [DecidableEq E] [DecidableEq V] [Fintype E] in
theorem eval_line_iff (star : V → Fin 3 → E) (hinj : ∀ v, Function.Injective (star v))
    (c : E → Fin 3) :
    eval (fun e => colorValue (c e)) (orientationPolynomial (lineOrientation star hinj)) ≠ 0 ↔
      Good star c := by
  have inj : Function.Injective colorValue := by
    intro a b h
    apply Fin.ext
    simpa [colorValue] using h
  have hs : ∀ i j : Fin 3, i ≠ j → i + 1 = j ∨ j + 1 = i := by decide
  simp only [orientationPolynomial, eval_prod, map_sub, eval_X, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies, sub_ne_zero, inj.ne_iff, lineOrientation]
  constructor
  · intro h v i j he
    by_contra hij
    rcases hs i j hij with hstep | hstep
    · exact h (v,i) (hstep ▸ he)
    · exact h (v,j) (hstep ▸ he.symm)
  · intro h a
    exact fun hc => (by simp : a.2 ≠ a.2 + 1) (h _ hc)

omit [DecidableEq V] in
theorem middle_color_count (star : V → Fin 3 → E)
    (htwo : ∀ e, endpointCount (fun a : V × Fin 3 => star a.1 a.2) Finset.univ e = 2)
    (c : E → Fin 3) (hgood : Good star c) :
    (Finset.univ.filter fun e => c e = 1).card * 2 = Fintype.card V := by
  let mid := Finset.univ.filter fun e => c e = 1
  have hfib (v : V) : (∑ j : Fin 3, if c (star v j) = 1 then 1 else 0 : ℕ) = 1 := by
    let p := Equiv.ofBijective (fun j => c (star v j)) ⟨hgood v, Finite.surjective_of_injective (hgood v)⟩
    calc
      _ = ∑ j : Fin 3, (if j = 1 then 1 else 0 : ℕ) := p.sum_comp _
      _ = 1 := by decide
  calc
    _ = ∑ e ∈ mid, endpointCount (fun a : V × Fin 3 => star a.1 a.2) Finset.univ e := by simp [htwo, mid]
    _ = ((Finset.univ : Finset (V × Fin 3)).filter fun a => star a.1 a.2 ∈ mid).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ = ∑ v : V, ∑ j : Fin 3, if c (star v j) = 1 then 1 else 0 := by
      rw [← Fintype.sum_prod_type' _]
      simp [mid]
    _ = _ := by simp [hfib]

omit [DecidableEq V] in
theorem proper_weights_equal (star : V → Fin 3 → E)
    (htwo : ∀ e, endpointCount (fun a : V × Fin 3 => star a.1 a.2) Finset.univ e = 2)
    {c d : E → Fin 3} (hc : Good star c) (hd : Good star d) :
    (∏ e, differenceWeight (c e)) = ∏ e, differenceWeight (d e) := by
  have h1 := middle_color_count star htwo c hc
  have h2 := middle_color_count star htwo d hd
  have hcard : (Finset.univ.filter fun e => c e = 1).card = (Finset.univ.filter fun e => d e = 1).card := by omega
  simp only [differenceWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, one_pow, mul_one, hcard]

/-- The external inputs to the planar cubic corollary are a Tait coloring
and equality of signs of proper edge colorings. The sign is measured by the
product of the three local differences at every vertex in a fixed cyclic order. -/
theorem corollary_7_5_of_tait_sign [Nonempty V] (star : V → Fin 3 → E)
    (hinj : ∀ v, Function.Injective (star v))
    (htwo : ∀ e, endpointCount (fun a : V × Fin 3 => star a.1 a.2) Finset.univ e = 2)
    (c₀ : E → Fin 3) (h₀ : Good star c₀)
    (hsign : ∀ c : E → Fin 3, Good star c →
      0 < eval (fun e => colorValue (c e)) (orientationPolynomial (lineOrientation star hinj)) *
          eval (fun e => colorValue (c₀ e)) (orientationPolynomial (lineOrientation star hinj))) :
    let G := underlying (lineOrientation star hinj)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  classical
  let D := lineOrientation star hinj
  let P := orientationPolynomial D
  let val (c : E → Fin 3) := eval (fun e => colorValue (c e)) P
  let w (c : E → Fin 3) := ∏ e, differenceWeight (c e)
  have hw : w c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => by simp [differenceWeight]; split <;> decide
  have hpositive (c : E → Fin 3) (hc : Good star c) :
      0 < (w c * val c) * (w c₀ * val c₀) := by
    have hw' : w c = w c₀ := proper_weights_equal star htwo hc h₀
    rw [hw', mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr hw) (hsign c hc)
  have hsum : 0 < ∑ c : E → Fin 3, (w c * val c) * (w c₀ * val c₀) := by
    apply Finset.sum_pos' _ ⟨c₀, Finset.mem_univ _, hpositive c₀ h₀⟩
    intro c _
    by_cases hc : Good star c
    · exact (hpositive c hc).le
    · have hz : val c = 0 := not_ne_iff.mp (fun h => hc ((eval_line_iff star hinj c).mp h))
      simp [hz]
  have hcard : Fintype.card (V × Fin 3) = Fintype.card E * 2 := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (V × Fin 3))
      (Finset.univ : Finset E) (fun a => star a.1 a.2)
    change (∑ e, endpointCount (fun a : V × Fin 3 => star a.1 a.2) Finset.univ e) = _ at h
    simpa [htwo] using h.symm
  have hd : P.totalDegree ≤ Fintype.card E * 2 := hcard ▸ orientation_degree_le D
  have hcoef : P.coeff centralExponent ≠ 0 := by
    intro hz
    rw [← Finset.sum_mul] at hsum
    change 0 < (∑ c : E → Fin 3, (∏ e, differenceWeight (c e)) * eval (fun e => colorValue (c e)) P) * _ at hsum
    rw [signed_grid_coefficient P hd, hz, zero_mul, zero_mul] at hsum
    exact (lt_irrefl _ hsum)
  have hexp : exponentVector D.tail Finset.univ = centralExponent := by
    ext e
    rw [exponentVector_apply, centralExponent_apply]
    exact htwo e
  have hpar : evenCount D ≠ oddCount D := by
    intro h
    apply hcoef
    rw [← hexp, show P = orientationPolynomial D by rfl, orientation_coefficient, h, sub_self]
  obtain ⟨v⟩ := ‹Nonempty V›
  have edge (j : Fin 3) : (underlying D).Adj (star v j) (star v (j + 1)) :=
    ⟨(v, j), Or.inl ⟨rfl, rfl⟩⟩
  exact three_minima_of_parity D (fun e => (htwo e).le) hpar (edge 0) (edge 1) (edge 2)

end MathPapers.Combinatorics.CubicEdgeColoring
