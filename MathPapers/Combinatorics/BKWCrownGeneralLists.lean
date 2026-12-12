import MathPapers.Combinatorics.BKWCrownGeneralEndpoints
import MathPapers.Combinatorics.BKWCrownGeneralSelection

/-! Exact list total chromatic number of every odd-prime order crown. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralLists

open BKWSectionSevenQuestions BKWSevenChoice BKWCrownGeneralGraph
  BKWCrownGeneralEndpoints BKWCrownGeneralSelection BKWCrownGeneralCoefficient

variable {n : ℕ}

theorem lists_of_excess (nz : excess n ≠ 0) : mixedChoosable (graph n) (n+1) (n+1) :=
  realize (select ((coefficient_iff n).mpr nz))

theorem sharp_of_lists (h : mixedChoosable (graph n) (n+1) (n+1)) (pos : 0 < n) :
    IsLeast {k | totalChoosable (graph n) k} (n+1) := by
  refine ⟨h,fun k hk => ?_⟩
  have lower := total_lower (graph n) (by rwa [maximum]) hk
  simpa only [maximum] using lower

theorem lists [Fact (n+1).Prime] (odd : 2 < n+1) :
    mixedChoosable (graph n) (n+1) (n+1) :=
  realize (prime_grid odd)

theorem list_number [Fact (n+1).Prime] (odd : 2 < n+1) :
    IsLeast {k | totalChoosable (graph n) k} (n+1) :=
  sharp_of_lists (lists odd) (by omega)

theorem conjecture_C [Fact (n+1).Prime] (odd : 2 < n+1) :
    mixedChoosable (graph n) (BKWShannon.maxDegree (graph n)+2)
      (BKWShannon.maxDegree (graph n)+1) := by
  rw [maximum]
  intro V E hv he
  exact lists odd V E (fun i => (Nat.le_succ _).trans (hv i)) he

theorem six_cycle : IsLeast {k | totalChoosable (graph 2) k} 3 := by
  letI : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
  exact list_number (n := 2) (by decide)

theorem order_seven : IsLeast {k | totalChoosable (graph 6) k} 7 := by
  letI : Fact (Nat.Prime (6+1)) := ⟨by decide⟩
  exact list_number (n := 6) (by decide)

end MathPapers.Combinatorics.BKWCrownGeneralLists
