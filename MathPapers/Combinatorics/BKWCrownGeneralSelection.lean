import MathPapers.Combinatorics.BKWCrownGeneralCoefficient
import Mathlib.Combinatorics.Nullstellensatz

/-! Arbitrary natural-number lists on all total-colouring objects. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralSelection

open Finset MvPolynomial BKWCrownGeneralGrid BKWCrownGeneralPolynomial

variable {n : ℕ}

theorem select (hc : (poly n).coeff (target n) ≠ 0) (L : Cell n → Finset ℕ) (large : ∀ v, n+1 ≤ (L v).card) :
    ∃ c : Cell n → ℕ, (∀ v, c v ∈ L v) ∧ Good c := by
  classical
  let S (v : Cell n) : Finset ℤ := (L v).image Int.ofNat
  have gt (v : Cell n) : target n v < (S v).card := by
    rw [target_apply,show (S v).card = (L v).card from card_image_of_injective _ Int.ofNat_injective]
    exact large v
  have degree : (target n).degree = ∑ v, target n v := by
    change (target n).sum (fun _ x => x) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hd : (poly n).totalDegree = (target n).degree :=
    le_antisymm (degree ▸ degree_bound n : (poly n).totalDegree ≤ (target n).degree) (le_totalDegree (mem_support_iff.mpr hc))
  obtain ⟨x,mem,nonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd S gt
  have proper := formula_ne_zero.mp (eval_poly x ▸ nonzero : formula x ≠ 0)
  let c (v : Cell n) := (x v).toNat
  have valid (v : Cell n) : c v ∈ L v ∧ (c v : ℤ) = x v := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem v)
    dsimp [c]; rw [←eq]; exact ⟨hz,rfl⟩
  have liftEq {u v : Cell n} (h : c u = c v) : x u = x v :=
    (valid u).2.symm.trans ((congrArg Int.ofNat h).trans (valid v).2)
  exact ⟨c,fun v => (valid v).1,fun i _ _ eq => proper.1 i (liftEq eq),
    fun j _ _ eq => proper.2.1 j (liftEq eq),fun i j ne eq => proper.2.2 i j ne (liftEq eq)⟩

theorem prime_grid [Fact (n+1).Prime] (odd : 2 < n+1)
    (L : Cell n → Finset ℕ) (large : ∀ v, n+1 ≤ (L v).card) :
    ∃ c : Cell n → ℕ, (∀ v, c v ∈ L v) ∧ Good c :=
  select (BKWCrownGeneralCoefficient.coefficient odd) L large

end MathPapers.Combinatorics.BKWCrownGeneralSelection
