import MathPapers.Combinatorics.BKWBalancedSubgraphs
import MathPapers.Combinatorics.BKWLocalShore
import MathPapers.Combinatorics.CGMNReplacementSimple
import MathPapers.Combinatorics.BKWEightConfigurations

/-! Order and shore-size consequences of the mixed budgets. The thin-shore
criterion saves one colour on every edge; the six-vertex case uses K₃,₃. -/
namespace MathPapers.Combinatorics.BKWBalancedOrder

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleSubgraphs BKWRectangleComponents BKWSectionSevenQuestions BKWBalancedSubgraphs
variable {n m : ℕ}

def shoreSet (side : Fin n → Bool) (b : Bool) := univ.filter (fun x => side x = b)

theorem shore_sum (side : Fin n → Bool) :
    (shoreSet side false).card + (shoreSet side true).card = n := by
  simpa [shoreSet] using filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n))) (fun x => side x = false)

theorem flip (G : Multi n m) {s} (h : twoColor G univ s) :
    twoColor G univ (fun x => !(s x)) := by
  intro x hx y hy adj
  simpa using h x hx y hy adj

theorem degree_le_opposite (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (x : Fin n) : (star G x).card ≤ (shoreSet s (!(s x))).card := by
  have opp : BKWSevenSurface.simple G := by
    intro v e he f hf eq
    apply hs
    exact (CGMNReplacementSimple.key_of_incident (mem_filter.mp he).2).trans
      ((congrArg (fun y => s(v,y)) eq).trans (CGMNReplacementSimple.key_of_incident (mem_filter.mp hf).2).symm)
  change BKWEightConfigurations.deg G x ≤ _
  rw [←BKWEightConfigurations.neighbor_count opp]
  apply card_le_card
  intro y hy
  have h := bp x (mem_univ _) y (mem_univ _) (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,by cases hx : s x <;> cases hy' : s y <;> simp_all⟩

theorem thin_shore (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (small : 2 * (shoreSet s false).card ≤ maxDegree G + 1) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G) := by
  apply BKWLocalShore.local_shore G s bp
  intro x hx
  have deg := degree_le_opposite G hs s bp x
  rw [hx] at deg
  have := neighbor_degree G univ x
  simp only [Bool.not_true] at deg
  omega

theorem either_shore (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (small : 2 * min (shoreSet s false).card (shoreSet s true).card ≤ maxDegree G + 1) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G) := by
  rcases le_total (shoreSet s false).card (shoreSet s true).card with h|h
  · exact thin_shore G hs s bp (by simpa only [min_eq_left h] using small)
  · apply thin_shore G hs (fun x => !(s x)) (flip G bp)
    rw [min_eq_right h] at small
    simpa [shoreSet] using small

theorem order_bound (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : n ≤ maxDegree G + (maxDegree G + 1) / 2) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G) := by
  apply either_shore G hs s bp
  have D : maxDegree G ≤ max (shoreSet s false).card (shoreSet s true).card := by
    apply Finset.sup_le
    intro x _
    have bound := degree_le_opposite G hs s bp x
    cases hx : s x
    · rw [hx] at bound
      exact bound.trans (le_max_right _ _)
    · rw [hx] at bound
      exact bound.trans (le_max_left _ _)
  have := shore_sum s
  omega

theorem six_vertices (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : n ≤ 6) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  have he' := fun e => (Nat.le_succ (maxDegree G)).trans (he e)
  by_cases small : maxDegree G ≤ 2
  · exact small_degree G ⟨s,bp⟩ small V E hv he'
  by_cases thin : 2 * min (shoreSet s false).card (shoreSet s true).card ≤ maxDegree G+1
  · exact either_shore G hs s bp thin V E hv he'
  have sum := shore_sum s
  have l : (shoreSet s false).card ≤ 3 := by omega
  have r : (shoreSet s true).card ≤ 3 := by omega
  apply three_components G s hs bp _ V E (fun x => (by omega : 5 ≤ maxDegree G+2).trans (hv x))
    (fun e => (by omega : 4 ≤ maxDegree G+1).trans (he e))
  intro x _
  have sub (b : Bool) : part G s x b ⊆ shoreSet s b := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  exact ⟨(card_le_card (sub false)).trans l,(card_le_card (sub true)).trans r⟩

end MathPapers.Combinatorics.BKWBalancedOrder
