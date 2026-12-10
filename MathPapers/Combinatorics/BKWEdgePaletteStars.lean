import MathPapers.Combinatorics.BKWEdgePaletteCommon

/-! A graph-only sufficient condition: on one shore each vertex meets at most one row at a maximum-degree endpoint. -/
namespace MathPapers.Combinatorics.BKWEdgePaletteStars
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWEdgePalette BKWShannon
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def highRows (G : Multi n m) (D : ℕ) (x : Fin n) := (star G x).filter fun e => D ≤ endpointMax G e

theorem tight_subset (G : Multi n m) (E : Input m C) (D : ℕ) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) (x) :
    (star G x).filter (tight G E) ⊆ highRows G D x := by
  intro e h
  obtain ⟨hit,t⟩ := mem_filter.mp h
  have := he e
  unfold tight at t
  exact mem_filter.mpr ⟨hit,by omega⟩

theorem excluded_bound (G : Multi n m) (E : Input m C) (D : ℕ) (cap : maxDegree G ≤ D)
    (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) {x} (high : (highRows G D x).card ≤ 1) :
    (excluded G E x).card ≤ D+1 := by
  let T := (star G x).filter (tight G E)
  have only : T.card ≤ 1 := (card_le_card (tight_subset G E D he x)).trans high
  by_cases ne : T.Nonempty
  · obtain ⟨e,mem⟩ := ne
    have reach : excluded G E x ⊆ (E.get e).toFinset := by
      intro c hc
      obtain ⟨f,hf,cf⟩ := mem_biUnion.mp hc
      exact card_le_one.mp only f hf e mem ▸ cf
    have bound (z : Fin n) : (star G z).card ≤ D := (le_sup (f := fun z => (star G z).card) (mem_univ z)).trans cap
    have top : endpointMax G e ≤ D := max_le (bound _) (bound _)
    exact (card_le_card reach).trans ((mem_filter.mp mem).2.trans (Nat.add_le_add_right top 1))
  · have eq := not_nonempty_iff_eq_empty.mp ne
    change (T.biUnion _).card ≤ D+1
    simp [eq]

theorem solve_high (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side) {D} (cap : maxDegree G ≤ D)
    (single : ∀ x, side x = false → (highRows G D x).card ≤ 1) (V : Input n C) (E : Input m C)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) :
    ∃ w, solve G side V E = some w ∧ totalLegal G V E w := by
  have bound (z : Fin n) : (star G z).card ≤ D := (le_sup (f := fun z => (star G z).card) (mem_univ z)).trans cap
  have left (x) (hx : side x = false) : ∃ c ∈ V.get x, c ∉ excluded G E x := by
    have small := excluded_bound G E D cap he (single x hx)
    have enough := hv x
    have notSub : ¬ (V.get x).toFinset ⊆ excluded G E x := by intro h; have := card_le_card h; omega
    obtain ⟨c,mv,out⟩ := not_subset.mp notSub
    exact ⟨c,List.mem_toFinset.mp mv,out⟩
  exact solve_correct G side V E bp left (fun x _ =>
    ((neighbor_degree G univ x).trans (bound x)).trans_lt (by have := hv x; omega)) (fun e =>
    (Nat.add_le_add_right (max_le (bound _) (bound _)) 1).trans (he e))

theorem mixed (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side) {D} (cap : maxDegree G ≤ D)
    (single : ∀ x, side x = false → (highRows G D x).card ≤ 1) :
    BKWSectionSevenQuestions.mixedChoosable G (D+2) (D+1) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := solve_high G side bp cap single V E hv he
  exact ⟨w,ok⟩

end MathPapers.Combinatorics.BKWEdgePaletteStars
