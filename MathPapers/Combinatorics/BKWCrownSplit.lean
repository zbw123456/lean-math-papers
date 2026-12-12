import MathPapers.Combinatorics.BKWCrownSplitTable

/-! Ordinary and list total numbers across a disjoint union. -/
namespace MathPapers.Combinatorics.BKWCrownSplit
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWCoreSets BKWCoreInduced
  BKWVariableLists BKWTotalColoring BKWCoreTransfer BKWSevenChoice
  BKWCrownSplitTable BKWCrownNumbers BKWCrownNumbersPalette CGMNReplacementBounds CGMNColorGap
variable {n m k : ℕ}

theorem list_iff (G : Multi n m) {S : Nodes n} (h : Closed G S) :
    totalChoosable G k ↔ totalChoosable (induced G S) k ∧ totalChoosable (induced G Sᶜ) k := by
  constructor
  · intro ok
    exact ⟨induced_mixed G S (a := k) (b := k) ok,induced_mixed G Sᶜ (a := k) (b := k) ok⟩
  · rintro ⟨a,b⟩ V E hv he
    apply assemble G h V E
    · exact a _ _ (by simpa using fun i => hv (BKWNineRestriction.embed S i))
        (by simpa using fun i => he (BKWNineRestriction.embed (rows G S) i))
    · exact b _ _ (by simpa using fun i => hv (BKWNineRestriction.embed Sᶜ i))
        (by simpa using fun i => he (BKWNineRestriction.embed (rows G Sᶜ) i))

theorem ordinary_iff (G : Multi n m) {S : Nodes n} (h : Closed G S) :
    ordinaryColorable G k ↔ ordinaryColorable (induced G S) k ∧ ordinaryColorable (induced G Sᶜ) k := by
  constructor
  · intro ok
    exact ⟨ordinary_induced G S ok,ordinary_induced G Sᶜ ok⟩
  · rintro ⟨a,b⟩
    exact assemble G h (palette n k) (palette m k)
      (by simpa only [palette_restrict] using a) (by simpa only [palette_restrict] using b)

theorem list_max (G : Multi n m) {S : Nodes n} (h : Closed G S) :
    totalListNumber G = max (totalListNumber (induced G S)) (totalListNumber (induced G Sᶜ)) := by
  apply le_antisymm
  · exact (list_min G).2 ((list_iff G h).mpr
      ⟨lists_mono _ (list_min _).1 (le_max_left ..),lists_mono _ (list_min _).1 (le_max_right ..)⟩)
  · obtain ⟨a,b⟩ := (list_iff G h).mp (list_min G).1
    exact max_le ((list_min _).2 a) ((list_min _).2 b)

theorem ordinary_max (G : Multi n m) {S : Nodes n} (h : Closed G S) :
    totalNumber G = max (totalNumber (induced G S)) (totalNumber (induced G Sᶜ)) := by
  apply le_antisymm
  · exact (ordinary_min G).2 ((ordinary_iff G h).mpr
      ⟨ordinary_mono _ (ordinary_min _).1 (le_max_left ..),ordinary_mono _ (ordinary_min _).1 (le_max_right ..)⟩)
  · obtain ⟨a,b⟩ := (ordinary_iff G h).mp (ordinary_min G).1
    exact max_le ((ordinary_min _).2 a) ((ordinary_min _).2 b)

theorem either_side (G : Multi n m) {S : Nodes n} (h : Closed G S)
    (gap : totalNumber G + k ≤ totalListNumber G) :
    totalNumber (induced G S) + k ≤ totalListNumber (induced G S) ∨
    totalNumber (induced G Sᶜ) + k ≤ totalListNumber (induced G Sᶜ) := by
  rw [ordinary_max G h,list_max G h] at gap
  omega

end MathPapers.Combinatorics.BKWCrownSplit
