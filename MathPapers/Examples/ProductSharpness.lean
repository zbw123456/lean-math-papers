import MathPapers.Combinatorics.ProductSharpness

open MathPapers.Combinatorics.AlonProduct MathPapers.Combinatorics.AlonProductSharp

namespace MathPapers.Examples.ProductSharpness

theorem progression_mod_seven :
    productRestrictedSums (progression 1 (2 : ZMod 7) 3) (progression 1 2 2) = {4, 6} := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [(progression_exact (p := 7) (u := 2) (v := 1) (by decide) (by decide) (by decide)
    2 (by decide) (by decide)).1]
  decide

/-- At total size p+2, the distinct inverse points 2 and 3 exclude their sum 0. -/
theorem critical_mod_five :
    productRestrictedSums ({2, 3, 4} : Finset (ZMod 5)) {0, 2, 3, 4} = Finset.univ.erase 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hi : (2 : ZMod 5)⁻¹ = 3 := by
    apply mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)
    rw [mul_inv_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)]
    decide
  have he := (critical_pair (p := 5) (k := 3) (l := 4) (by decide) (by decide)
    (by decide) (by decide)).2.2
  rw [hi] at he
  let A := progression (2 : ZMod 5) (3 - 2) 3
  have hA : ({2, 3, 4} : Finset (ZMod 5)) = A := by decide
  have hB : ({0, 2, 3, 4} : Finset (ZMod 5)) = reflectedRight A 2 3 := by decide
  calc
    _ = productRestrictedSums A (reflectedRight A 2 3) := congrArg₂ productRestrictedSums hA hB
    _ = Finset.univ.erase (2 + 3) := he
    _ = Finset.univ.erase 0 := by decide

theorem no_endpoint_step_on_critical_line (d : ZMod 5)
    (he : (1 + 2 * d) * (1 + 3 * d) = 1) : d = 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact endpoint_step_degenerates (p := 5) (u := 2) (v := 3) (by decide) (by decide) rfl d he

theorem exceptional_mod_two (A B : Finset (ZMod 2)) (hA : A.card = 2) (hB : B.card = 2) :
    productRestrictedSums A B = Finset.univ := small_prime_critical (by decide) A B (by omega)

theorem exceptional_mod_three (A B : Finset (ZMod 3))
    (h : (A.card = 2 ∧ B.card = 3) ∨ (A.card = 3 ∧ B.card = 2)) :
    productRestrictedSums A B = Finset.univ := small_prime_critical (by decide) A B (by omega)

theorem saturation_threshold (A B : Finset (ZMod 5)) (hA : A.card = 4) (hB : B.card = 4) :
    productRestrictedSums A B = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ A B (by omega)

theorem strict_saturation (A B : Finset (ZMod 5)) (hA : A.card = 5) (hB : B.card = 4) :
    productRestrictedSums A B = Finset.univ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact saturated_eq_univ A B (by omega)

theorem two_singletons {p : ℕ} [Fact p.Prime] :
    ∃ B : Finset (ZMod p), B.card = 1 ∧ (productRestrictedSums {1} B).card = 0 :=
  (singleton_minimum (l := 1) (by decide) (Fact.out : p.Prime).one_lt.le).2

end MathPapers.Examples.ProductSharpness
