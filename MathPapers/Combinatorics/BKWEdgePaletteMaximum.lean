import MathPapers.Combinatorics.BKWEdgePaletteStars
import MathPapers.Combinatorics.BKWSevenSurface
import MathPapers.Combinatorics.BKWSevenAlternator

/-! Unique maximum degree. Parallel rows are allowed away from the maximum-degree vertex. -/
namespace MathPapers.Combinatorics.BKWEdgePaletteMaximum
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWEdgePaletteStars BKWShannon BKWSevenState
variable {n m : ℕ}

theorem high_endpoint (G : Multi n m) {D} (z : Fin n) (unique : ∀ x, D ≤ (star G x).card → x=z)
    {e} (h : D ≤ endpointMax G e) : incident G z e := by
  obtain a|b := (le_max_iff.mp h)
  · exact Or.inl (unique _ a).symm
  · exact Or.inr (unique _ b).symm

theorem single_row (G : Multi n m) {D} (z : Fin n) (unique : ∀ x, D ≤ (star G x).card → x=z)
    (simple_at : Set.InjOn (opposite G z) (star G z : Set (Fin m))) {x} (diff : x ≠ z) :
    (highRows G D x).card ≤ 1 := by
  have ends (e) (h : e ∈ highRows G D x) : e ∈ star G z ∧ opposite G z e = x := by
    obtain ⟨hit,deg⟩ := mem_filter.mp h
    have ze := high_endpoint G z unique deg
    refine ⟨mem_filter.mpr ⟨mem_univ _,ze⟩,?_⟩
    have xe := (mem_filter.mp hit).2
    rcases BKWSevenAlternator.ends G ze with ⟨a,b⟩|⟨a,b⟩ <;> rcases xe with c|c
    · exact (diff (c.trans a.symm)).elim
    · exact b.trans c.symm
    · exact b.trans c.symm
    · exact (diff (c.trans a.symm)).elim
  exact card_le_one.mpr fun e he f hf => simple_at (ends _ he).1 (ends _ hf).1 ((ends _ he).2.trans (ends _ hf).2.symm)

def sameSide (G : Multi n m) (z : Fin n) (x : Fin n) := (partition G).get x == (partition G).get z

theorem maximum_shore (G : Multi n m) (z : Fin n) (bp : ∃ b, twoColor G univ b)
    (unique : ∀ x, (star G x).card = maxDegree G → x=z)
    (simple_at : Set.InjOn (opposite G z) (star G z : Set (Fin m))) :
    twoColor G univ (sameSide G z) ∧ ∀ x, sameSide G z x = false → (highRows G (maxDegree G) x).card ≤ 1 := by
  have side : twoColor G univ (sameSide G z) := by
    intro x hx y hy rel
    have h := BKWEdgePaletteCommon.computed_shores G bp x hx y hy rel
    unfold sameSide
    cases a : (partition G).get x <;> cases b : (partition G).get y <;> cases c : (partition G).get z <;> simp_all
  refine ⟨side,?_⟩
  intro x hx
  apply single_row G z _ simple_at
  · intro eq; subst x; simp [sameSide] at hx
  · intro y large
    exact unique _ (le_antisymm (le_sup (f := fun a => (star G a).card) (mem_univ y)) large)

theorem solve_maximum {C : Type*} [DecidableEq C] (G : Multi n m) (z : Fin n) (bp : ∃ b, twoColor G univ b)
    (unique : ∀ x, (star G x).card = maxDegree G → x=z)
    (simple_at : Set.InjOn (opposite G z) (star G z : Set (Fin m))) (V : Input n C) (E : Input m C)
    (hv : ∀ x, maxDegree G+2 ≤ (V.get x).toFinset.card) (he : ∀ e, maxDegree G+1 ≤ (E.get e).toFinset.card) :
    ∃ w, BKWEdgePalette.solve G (sameSide G z) V E = some w ∧ totalLegal G V E w := by
  obtain ⟨side,single⟩ := maximum_shore G z bp unique simple_at
  exact solve_high G _ side le_rfl single V E hv he

theorem unique_maximum (G : Multi n m) (z : Fin n) (bp : ∃ b, twoColor G univ b)
    (unique : ∀ x, (star G x).card = maxDegree G → x=z)
    (simple_at : Set.InjOn (opposite G z) (star G z : Set (Fin m))) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := solve_maximum G z bp unique simple_at V E hv he
  exact ⟨w,ok⟩

theorem simple_unique_maximum (G : Multi n m) (bp : ∃ b, twoColor G univ b) (sg : BKWSevenSurface.simple G)
    (unique : ∃ z, ∀ x, (star G x).card = maxDegree G → x=z) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  obtain ⟨z,h⟩ := unique
  exact unique_maximum G z bp h (sg z)

end MathPapers.Combinatorics.BKWEdgePaletteMaximum
