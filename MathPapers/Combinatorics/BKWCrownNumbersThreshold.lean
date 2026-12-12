import MathPapers.Combinatorics.BKWCrownNumbersPalette

/-! No assumption that the core is bipartite, simple or nonempty. -/
namespace MathPapers.Combinatorics.BKWCrownNumbersThreshold
open Finset BKWCut BKWSevenChoice BKWShannon BKWForestBundles BKWForestSharp
  BKWCoreTransfer BKWCoreSets BKWCrownCoreLeaf BKWCrownCoreTransfer
  CGMNReplacementBounds BKWCrownNumbersPalette BKWSevenPaint
variable {n m k : ℕ}

theorem no_vertices (G : Multi 0 m) : totalChoosable G k := by
  have zero : m = 0 := by
    by_contra h
    exact Fin.elim0 (G.first.get ⟨0,by omega⟩)
  subst m
  exact BKWCrownCoreExamples.no_items G k

theorem list_iff (G : Multi n m) :
    totalChoosable G k ↔ number G ≤ k ∧ totalChoosable (graph G) k := by
  constructor
  · intro h
    exact ⟨ordinary_lower G (ordinary_of_lists G h),induced_mixed G (core G) (a := k) (b := k) h⟩
  · rintro ⟨bound,h⟩
    cases n with
    | zero => exact no_vertices G
    | succ n =>
      obtain ⟨D,rfl,cap,room⟩ := cap_room G (Nat.succ_pos _) bound
      exact lift_uniform G cap room h

theorem ordinary_iff (G : Multi n m) :
    ordinaryColorable G k ↔ number G ≤ k ∧ ordinaryColorable (graph G) k := by
  constructor
  · intro h
    exact ⟨ordinary_lower G h,ordinary_induced G (core G) h⟩
  · rintro ⟨bound,h⟩
    cases n with
    | zero => exact ordinary_of_lists G (no_vertices G)
    | succ n =>
      obtain ⟨D,rfl,cap,room⟩ := cap_room G (Nat.succ_pos _) bound
      exact ordinary_lift G cap room h

theorem list_least (G : Multi n m) (h : IsLeast {k | totalChoosable (graph G) k} k) :
    IsLeast {l | totalChoosable G l} (max (number G) k) := by
  refine ⟨(list_iff G).mpr ⟨le_max_left ..,lists_mono _ h.1 (le_max_right ..)⟩,?_⟩
  intro l ok
  obtain ⟨le,small⟩ := (list_iff G).mp ok
  exact max_le le (h.2 small)

theorem ordinary_least (G : Multi n m) (h : IsLeast {k | ordinaryColorable (graph G) k} k) :
    IsLeast {l | ordinaryColorable G l} (max (number G) k) := by
  refine ⟨(ordinary_iff G).mpr ⟨le_max_left ..,ordinary_mono _ h.1 (le_max_right ..)⟩,?_⟩
  intro l ok
  obtain ⟨le,small⟩ := (ordinary_iff G).mp ok
  exact max_le le (h.2 small)

theorem finite_budget (G : Multi n m) : totalChoosable G (n+m) := by
  intro V E hv he
  have supply (x : Item n m) : n+m ≤ (lists V E x).toFinset.card := by
    cases x with
    | inl v => exact hv v
    | inr e => exact he e
  have extend_all (S : Active n m) : ∃ w, valid G (lists V E) S w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨table (fun _ => none),by simp [valid]⟩
    | @insert x S hx ih =>
      obtain ⟨w,ok⟩ := ih
      refine ⟨_,extend G _ S x w ok hx ?_⟩
      have le : (insert x S).card ≤ n+m := by simpa [Item] using card_le_univ (insert x S)
      rw [card_insert_of_not_mem hx] at le
      exact lt_of_le_of_lt (card_le_card (filter_subset ..)) (le.trans (supply x))
  obtain ⟨w,ok⟩ := extend_all (BKWTheoremSeven.start n m 1)
  obtain ⟨v,c,_,_,good⟩ := BKWTheoremSeven.total_result G V E w ok
  exact ⟨(v,c),good⟩

end MathPapers.Combinatorics.BKWCrownNumbersThreshold
