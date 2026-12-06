import MathPapers.Combinatorics.CauchyDavenport

/-! Kernel-checked finite examples: sharpness and necessity of hypotheses. -/

open scoped Pointwise

namespace MathPapers.Examples

/-- The lower bound is attained by two short intervals modulo seven. -/
theorem sumset_bound_sharp_mod_seven :
    (({0, 1, 2} : Finset (ZMod 7)) + {0, 1}).card = 4 := by
  decide

/-- Nonemptiness matters: an empty set gives an empty sumset. -/
theorem sumset_bound_fails_for_empty :
    ¬ min 5 ((∅ : Finset (ZMod 5)).card + ({0, 1} : Finset (ZMod 5)).card - 1) ≤
      ((∅ : Finset (ZMod 5)) + {0, 1}).card := by
  decide

/-- Primality matters: the order-two subgroup modulo six violates the proposed bound. -/
theorem sumset_bound_fails_for_composite :
    ¬ min 6 (({0, 3} : Finset (ZMod 6)).card + ({0, 3} : Finset (ZMod 6)).card - 1) ≤
      (({0, 3} : Finset (ZMod 6)) + {0, 3}).card := by
  decide

/-- The polynomial proof includes the smallest prime and degree-zero singleton case. -/
theorem polynomial_bound_singletons_mod_two :
    min 2 (({0} : Finset (ZMod 2)).card + ({1} : Finset (ZMod 2)).card - 1) ≤
      (({0} : Finset (ZMod 2)) + {1}).card :=
  MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial (by decide) _ _
    (by simp) (by simp)

/-- The dense branch gives the entire field, without first invoking a sumset bound. -/
theorem polynomial_dense_mod_three :
    ({0, 1} : Finset (ZMod 3)) + {0, 1} = Finset.univ :=
  MathPapers.Combinatorics.Alon.dense_sumset_eq_univ _ _ (by decide)

/-- The empty product used in the degree-zero case has constant coefficient one. -/
theorem polynomial_empty_top_coeff :
    MvPolynomial.coeff (MathPapers.Combinatorics.Alon.exponent 0 0)
      (MathPapers.Combinatorics.Alon.sumPolynomial (∅ : Finset (ZMod 2))) = 1 := by
  simpa using MathPapers.Combinatorics.Alon.sumPolynomial_top_coeff
    (∅ : Finset (ZMod 2)) 0 0 rfl

end MathPapers.Examples
