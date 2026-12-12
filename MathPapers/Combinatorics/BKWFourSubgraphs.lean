import MathPapers.Combinatorics.ACKResidualShore
import MathPapers.Combinatorics.BKWFourFour

/-! Restrictions of the exact four-by-four coefficient to components and
2-cores. Up to eight vertices and maximum degree at least four, the only
thin-shore gap is the three-by-five case of the asymmetric list bound. -/
namespace MathPapers.Combinatorics.BKWFourSubgraphs
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleRestriction BKWRectangleSubgraphs BKWRectangleComponents BKWSectionSevenQuestions
open BKWBalancedSubgraphs BKWBalancedOrder
variable {n m : ℕ} {I : Type*}

theorem four_profile (G : Multi n m) (P : Layout G I 4 4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, (P.vertex x).2.elim (fun _ => 4) (fun _ => 6) ≤ (V.get x).toFinset.card)
    (he : ∀ e, 5 ≤ (E.get e).toFinset.card) : ∃ w, totalLegal G V E w :=
  pullback_profile G P (fun _ => 4) (fun _ => 6) (fun _ _ => 5) BKWFourFour.four_six_five V E hv he

theorem four_host : hostBudget 4 6 5 :=
  fun L R N hl hr hn => BKWFourFour.four_six_five L R N (fun i => (by decide : 4≤6).trans (hl i)) hr hn

theorem four_components (G : Multi n m) (s : Fin n → Bool) (hs : simple G) (bp : twoColor G univ s)
    (size : ∀ x, (star G x).Nonempty → (part G s x false).card ≤ 4 ∧ (part G s x true).card ≤ 4) :
    mixedChoosable G 6 5 := components G s hs bp (by decide : 1≤4) size four_host

theorem four_core (G : Multi n m) (cap : maxDegree G ≤ 4)
    (s : Fin (BKWNineRestriction.size (BKWCoreSets.core G)) → Bool) (hs : simple (BKWCoreTransfer.graph G))
    (bp : twoColor (BKWCoreTransfer.graph G) univ s)
    (size : ∀ x, (star (BKWCoreTransfer.graph G) x).Nonempty →
      (part (BKWCoreTransfer.graph G) s x false).card ≤ 4 ∧
      (part (BKWCoreTransfer.graph G) s x true).card ≤ 4) : mixedChoosable G 6 5 :=
  core_components G cap (by decide : 1≤4) s hs bp size four_host

theorem three_five (G : Multi n m) (s : Fin n → Bool) (hs : simple G) (bp : twoColor G univ s)
    (high : 4 ≤ maxDegree G) (l : (shoreSet s false).card=3) (r : (shoreSet s true).card≤7) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply ACKResidualShore.mixed G s hs bp
  · rw [l]
    omega
  · omega

theorem eight_vertices (G : Multi n m) (s : Fin n → Bool) (hs : simple G) (bp : twoColor G univ s)
    (high : 4 ≤ maxDegree G) (size : n ≤ 8) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  have he' := fun e => (Nat.le_succ (maxDegree G)).trans (he e)
  by_cases thin : 2*min (shoreSet s false).card (shoreSet s true).card ≤ maxDegree G+1
  · exact either_shore G hs s bp thin V E hv he'
  have sum := shore_sum s
  by_cases fits : (shoreSet s false).card ≤ 4 ∧ (shoreSet s true).card ≤ 4
  · apply four_components G s hs bp _ V E (fun x => (by omega : 6 ≤ maxDegree G+2).trans (hv x))
      (fun e => (by omega : 5 ≤ maxDegree G+1).trans (he e))
    intro x _
    have sub (b : Bool) : part G s x b ⊆ shoreSet s b := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    exact ⟨(card_le_card (sub false)).trans fits.1,(card_le_card (sub true)).trans fits.2⟩
  rcases le_total (shoreSet s false).card (shoreSet s true).card with left|right
  · exact three_five G s hs bp high (by omega) (by omega) V E hv he'
  · apply three_five G (fun x => !(s x)) hs (flip G bp) high _ _ V E hv he'
    · simpa [shoreSet] using (show (shoreSet s true).card=3 by omega)
    · simpa [shoreSet] using (show (shoreSet s false).card≤7 by omega)

-- Each original left vertex of K₃,₅ loses its own edge in the first
-- three columns. Both orientations of the elementary shore test fail.
def punctured : Multi 8 12 :=
  ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2],#v[4,5,6,7,3,5,6,7,3,4,6,7],by decide⟩

def side (x : Fin 8) := decide (3 ≤ x.val)

theorem punctured_budget : mixedChoosable punctured 6 4 := by
  have hd : maxDegree punctured=4 := by decide
  simpa only [hd] using three_five punctured side (by unfold simple Function.Injective; decide)
    (by unfold twoColor; decide) hd.ge (by decide) (by decide)

example : ¬BKWLocalShore.fits punctured side 4 ∧ ¬BKWLocalShore.fits punctured (fun x => !(side x)) 4 := by
  unfold BKWLocalShore.fits
  decide

end MathPapers.Combinatorics.BKWFourSubgraphs
