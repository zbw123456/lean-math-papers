import MathPapers.Combinatorics.BKWFourShoreFive
import MathPapers.Combinatorics.BKWFiveFive

/-! At most ten vertices and maximum degree at least five. The four-by-six
case even saves a colour at every edge. -/
namespace MathPapers.Combinatorics.BKWTenHighOrder
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents
variable {n m : ℕ}

theorem square (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (l : (shoreSet s false).card≤5) (r : (shoreSet s true).card≤5) : mixedChoosable G 7 6 := by
  apply BKWBalancedSubgraphs.components G s hs bp (by decide : 1≤5)
  · intro x _
    have sub (b : Bool) : part G s x b ⊆ shoreSet s b := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    exact ⟨(card_le_card (sub false)).trans l,(card_le_card (sub true)).trans r⟩
  · intro L R N hl hr he
    exact BKWFiveFive.matching_lists L R N (fun i => (by decide : 6≤7).trans (hl i)) hr
      (fun i j => (show (if i=j then 5 else 6)≤6 by split <;> decide).trans (he i j))

theorem ordered (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (high : 5≤maxDegree G) (shores : (shoreSet s false).card≤(shoreSet s true).card) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  have sum := shore_sum s
  by_cases thin : 2*(shoreSet s false).card≤maxDegree G+1
  · exact thin_shore G hs s bp thin V E hv (fun e => (Nat.le_succ _).trans (he e))
  by_cases four : (shoreSet s false).card=4
  · by_cases five : maxDegree G=5
    · apply BKWFourShoreFive.mixed G hs s bp four five.le V E
      · simpa only [five] using hv
      · exact fun e => (by omega : 5≤maxDegree G+1).trans (he e)
    · apply single_rectangle G s hs bp _ V E hv he
      intro _
      change (shoreSet s false).card<maxDegree G ∧ (shoreSet s true).card≤maxDegree G
      omega
  · apply square G hs s bp (by omega) (by omega) V E
    · exact fun x => (by omega : 7≤maxDegree G+2).trans (hv x)
    · exact fun e => (by omega : 6≤maxDegree G+1).trans (he e)

theorem high (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (degree : 5≤maxDegree G) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
  · exact ordered G hs s bp ord degree left
  · apply ordered G hs (fun x => !(s x)) (flip G bp) ord degree
    simpa [shoreSet] using right

end MathPapers.Combinatorics.BKWTenHighOrder
