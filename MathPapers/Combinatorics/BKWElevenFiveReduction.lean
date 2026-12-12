import MathPapers.Combinatorics.BKWElevenFiveMerge
import MathPapers.Combinatorics.BKWElevenFiveCrown
import MathPapers.Combinatorics.BKWElevenFiveSplice
import MathPapers.Combinatorics.BKWTenFinal
import MathPapers.Combinatorics.BKWWidthFour

/-! The maximum-degree-five question through order eleven reduces to
one explicit table. Its missing columns have multiplicities 2,1,1,1. -/
namespace MathPapers.Combinatorics.BKWElevenFiveReduction
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFiveTransfer
open BKWElevenFivePartitions BKWElevenFiveHosts BKWCubicSmallOrder
variable {n m : ℕ}

theorem six (h : Kind) (ne : h≠5) : mixedChoosable (host h) 7 6 := by
  by_cases sm : h≤2
  · exact BKWElevenFiveMerge.lists h sm
  by_cases mid : h=3 ∨ h=4
  · exact BKWElevenFiveSplice.mixed h mid
  have eq : h=6 := (by decide : ∀ i : Kind, i≠5 → ¬i≤2 → ¬(i=3 ∨ i=4) → i=6) h ne sm mid
  subst h
  intro V E hv he
  exact BKWElevenFiveCrown.lists V E (fun i => (by decide : 6≤7).trans (hv i)) he

theorem necessary (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (d : maxDegree G=5) (bad : ¬mixedChoosable G 7 6) :
    n=11 ∧ min (shoreSet s false).card (shoreSet s true).card=5 ∧
    embeds G (host 5) ∧ ¬mixedChoosable (host 5) 7 6 := by
  have big : ¬n≤10 := fun sm => bad (by simpa only [d] using BKWTenFinal.mixed G hs s bp sm)
  have wide : ¬min (shoreSet s false).card (shoreSet s true).card≤4 :=
    fun sm => bad (by simpa only [d] using BKWWidthFour.four G hs s bp sm)
  have tot := shore_sum s
  have choose : ∃ h, embeds G (host h) := by
    rcases le_total (shoreSet s false).card (shoreSet s true).card with l|r
    · exact reduce G s bp (by omega) (by omega) d.le
    · apply reduce G (fun x => !(s x)) (flip G bp) _ _ d.le
      · simpa [shoreSet] using (show (shoreSet s true).card=5 by omega)
      · simpa [shoreSet] using (show (shoreSet s false).card=6 by omega)
  obtain ⟨h,inc⟩ := choose
  have eq : h=5 := Classical.byContradiction fun ne => bad (restrict hs inc (six h ne))
  subst h
  exact ⟨by omega,by omega,inc,fun ok => bad (restrict hs inc ok)⟩

theorem equivalence :
    (∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤11 →
      maxDegree G=5 → mixedChoosable G 7 6) ↔ mixedChoosable (host 5) 7 6 := by
  constructor
  · exact fun all => all _ _ _ (facts 5).1 side (bipartite 5) le_rfl (facts 5).2
  · intro ok n m G hs s bp ord d
    by_contra bad
    exact (necessary G hs s bp ord d bad).2.2.2 ok

end MathPapers.Combinatorics.BKWElevenFiveReduction
