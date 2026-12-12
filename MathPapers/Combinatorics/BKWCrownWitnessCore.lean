import MathPapers.Combinatorics.BKWCrownNumbers
import MathPapers.Combinatorics.BKWCoreReduction
import MathPapers.Combinatorics.CGMNBipartiteGap

/-! Any positive gap survives passage to the core. -/
namespace MathPapers.Combinatorics.BKWCrownWitnessCore
open Finset BKWCut BKWRectangleSubgraphs BKWVertexGraph BKWCoreTransfer BKWCoreSets
  BKWCoreInduced BKWCoreReduction BKWNineRestriction CGMNColorGap BKWCrownNumbers
variable {n m k : ℕ}

theorem induced_simple (G : Multi n m) (S : Nodes n) (hs : simple G) :
    simple (induced G S) := by
  intro e f eq
  apply (embed (rows G S)).injective
  apply hs
  have same := congrArg (Sym2.map (embed S)) eq
  simpa only [Sym2.map_pair_eq,first_end,second_end] using same

theorem smaller (G : Multi n m) (low : ¬ minTwo G univ) : size (core G) < n := by
  have sub : core G ⊂ univ := by
    refine ⟨subset_univ _,fun h => low ?_⟩
    rw [← eq_univ_of_forall (fun x => h (mem_univ x))]
    exact (core_greatest G).1
  have strict : (core G).card < n := by simpa using card_lt_card sub
  let f : Fin (size (core G)) → ↥(core G) := fun x => ⟨embed _ x,member ..⟩
  have inj : Function.Injective f := fun _ _ h => (embed _).injective (congrArg Subtype.val h)
  exact lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective f inj) strict

theorem survives (G : Multi n m) (h : totalNumber G + k ≤ totalListNumber G) :
    totalNumber (graph G) + k ≤ totalListNumber (graph G) := by
  have := gap_le G
  have := comparison (graph G)
  omega

theorem same_list (G : Multi n m) (h : totalNumber G < totalListNumber G) :
    totalListNumber G = totalListNumber (graph G) := by
  rw [list_formula G,ordinary_formula G] at h
  rw [list_formula G]
  omega

theorem nonbipartite (G : Multi n m) (h : totalNumber G + 2 ≤ totalListNumber G) :
    ¬ ∃ s, twoColor G univ s := by
  intro bp
  have := CGMNBipartiteGap.bipartite_gap_le_one G bp
  omega

theorem witness (G : Multi n m) (h : totalNumber G + 2 ≤ totalListNumber G) :
    minTwo (graph G) univ ∧ (¬ ∃ s, twoColor (graph G) univ s) ∧
    totalListNumber G = totalListNumber (graph G) ∧
    totalNumber (graph G) + 2 ≤ totalListNumber (graph G) :=
  ⟨core_minimum G,nonbipartite _ (survives G h),same_list G (by omega),survives G h⟩

end MathPapers.Combinatorics.BKWCrownWitnessCore
