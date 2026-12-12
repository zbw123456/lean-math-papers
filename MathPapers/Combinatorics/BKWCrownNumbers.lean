import MathPapers.Combinatorics.BKWCrownNumbersThreshold
import MathPapers.Combinatorics.CGMNColorGap

/-! Exact formulae in the same conventions as CGMNColorGap, using only
the finite greedy budget to show the two minima are attained. -/
namespace MathPapers.Combinatorics.BKWCrownNumbers
open BKWCut BKWSevenChoice BKWForestBundles BKWForestSharp BKWCoreTransfer
  CGMNReplacementBounds CGMNColorGap BKWCrownNumbersThreshold
variable {n m : ℕ}

theorem list_min (G : Multi n m) : IsLeast {k | totalChoosable G k} (totalListNumber G) :=
  ⟨Nat.sInf_mem ⟨n+m,finite_budget G⟩,fun _ hk => Nat.sInf_le hk⟩

theorem ordinary_min (G : Multi n m) : IsLeast {k | ordinaryColorable G k} (totalNumber G) :=
  ⟨Nat.sInf_mem ⟨n+m,ordinary_of_lists G (finite_budget G)⟩,fun _ hk => Nat.sInf_le hk⟩

theorem list_formula (G : Multi n m) :
    totalListNumber G = max (number G) (totalListNumber (graph G)) :=
  (list_min G).unique (list_least G (list_min (graph G)))

theorem ordinary_formula (G : Multi n m) :
    totalNumber G = max (number G) (totalNumber (graph G)) :=
  (ordinary_min G).unique (ordinary_least G (ordinary_min (graph G)))

theorem comparison (G : Multi n m) : totalNumber G ≤ totalListNumber G :=
  (ordinary_min G).2 (ordinary_of_lists G (list_min G).1)

theorem gap (G : Multi n m) : totalListNumber G - totalNumber G =
    totalListNumber (graph G) - max (number G) (totalNumber (graph G)) := by
  rw [list_formula G,ordinary_formula G]
  omega

theorem gap_le (G : Multi n m) : totalListNumber G - totalNumber G ≤
    totalListNumber (graph G) - totalNumber (graph G) := by
  rw [gap]
  exact Nat.sub_le_sub_left (le_max_right ..) _

theorem equal_iff (G : Multi n m) : totalNumber G = totalListNumber G ↔
    totalNumber (graph G) = totalListNumber (graph G) ∨ totalListNumber (graph G) ≤ number G := by
  rw [list_formula G,ordinary_formula G]
  have := comparison (graph G)
  omega

theorem empty_core (G : Multi n m) (zero : BKWCoreSets.core G = ∅) :
    totalNumber G = number G ∧ totalListNumber G = number G := by
  have empty : totalChoosable (graph G) 0 := by
    unfold graph
    rw [zero]
    have none {a b} (J : Multi a b) (h : a = 0) : totalChoosable J 0 := by
      subst a
      exact no_vertices J
    exact none _ (by simp [BKWNineRestriction.size,BKWNineRestriction.ids])
  have small := (list_min (graph G)).2 empty
  have le := comparison (graph G)
  rw [ordinary_formula G,list_formula G]
  omega

end MathPapers.Combinatorics.BKWCrownNumbers
