import MathPapers.Combinatorics.BKWTheoremSeven

/-! Uniform lists on a star witness the two necessary lower bounds.
Natural labels suffice to define the list parameters of a finite graph. -/
namespace MathPapers.Combinatorics.BKWSevenChoice
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWDecomposition BKWShannon
variable {n m : ℕ}

def edgeChoosable (G : Multi n m) (l : ℕ) := ∀ E : Input m ℕ,
    (∀ e, l ≤ (E.get e).toFinset.card) → ∃ w, coloring G E w

def totalChoosable (G : Multi n m) (l : ℕ) := ∀ (V : Input n ℕ) (E : Input m ℕ),
    (∀ x, l ≤ (V.get x).toFinset.card) → (∀ e, l ≤ (E.get e).toFinset.card) → ∃ w, totalLegal G V E w

def palette (n l : ℕ) : Input n ℕ := Vector.replicate n (List.range l)

theorem palette_get (i : Fin n) (l : ℕ) : ((palette n l).get i).toFinset = range l := by ext; simp [palette,Vector.get]

theorem star_injection (G : Multi n m) {E : Input m ℕ} {w} (h : coloring G E w) (x) :
    Set.InjOn w.get (star G x : Set (Fin m)) := by
  intro e he f hf eq
  have a := (mem_filter.mp he).2
  exact h.2 _ _ (a.elim (fun h => Or.inl (h ▸ (mem_filter.mp hf).2)) (fun h => Or.inr (h ▸ (mem_filter.mp hf).2))) eq

theorem edge_lower (G : Multi n m) {l} (h : edgeChoosable G l) : maxDegree G ≤ l := by
  obtain ⟨w,ok⟩ := h (palette m l) (by simp [palette_get])
  apply Finset.sup_le
  intro x _
  simpa using card_le_card_of_injOn (s := star G x) (t := range l) w.get
    (fun e _ => by simpa [palette,Vector.get] using ok.1 e) (star_injection G ok x)

theorem total_lower (G : Multi n m) (positive : 0 < maxDegree G) {l} (h : totalChoosable G l) : maxDegree G+1 ≤ l := by
  obtain ⟨⟨v,w⟩,ok⟩ := h (palette n l) (palette m l) (by simp [palette_get]) (by simp [palette_get])
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra no
    have eq := not_nonempty_iff_eq_empty.mp no
    simp [maxDegree,eq] at positive
  obtain ⟨x,_,eq⟩ := exists_mem_eq_sup _ ne (fun x => (star G x).card)
  have hc : v.get x ∈ range l := by simpa [palette,Vector.get] using ok.1.1 x
  have bound : (star G x).card ≤ ((range l).erase (v.get x)).card := by
    apply card_le_card_of_injOn w.get _ (star_injection G ok.2.1 x)
    intro e he
    have inc := (mem_filter.mp he).2
    exact mem_erase.mpr ⟨inc.elim (fun h => h ▸ (ok.2.2 e).1) (fun h => h ▸ (ok.2.2 e).2),
      by simpa [palette,Vector.get] using ok.2.1.1 e⟩
  have size := card_erase_add_one hc
  change maxDegree G = _ at eq
  rw [card_range] at size
  omega

/-- The paragraph following 7(b) on p. 193, including the two relaxed
total-colouring thresholds for maximum degrees four and five. -/
theorem theorem_7_table (G : Multi n m) {D} (deg : maxDegree G=D) (three : 3≤D) :
    (BKWSevenDensity.madLE G (BKWSevenThreshold.numerator 1 (D-1)) (BKWSevenThreshold.q (D-1)) →
      IsLeast {l | edgeChoosable G l} D) ∧
    ((6≤D ∧ BKWSevenDensity.madLE G (BKWSevenThreshold.numerator 1 (D-1)) (BKWSevenThreshold.q (D-1))) ∨
      (D=5 ∧ BKWSevenDensity.madLE G 3 1) ∨ (D=4 ∧ BKWSevenDensity.madLE G 5 2) →
      IsLeast {l | totalChoosable G l} (D+1)) := by
  constructor
  · intro mad
    refine ⟨fun E he => ?_,fun _ h => deg ▸ edge_lower G h⟩
    exact (BKWTheoremSeven.theorem_7b_edges G E deg.le (by decide : 0<1) (by omega) (by omega) mad (by simpa using he)).imp (fun _ x => x.2)
  · intro cond
    refine ⟨fun V E hv he => ?_,fun _ h => deg ▸ total_lower G (by omega) h⟩
    have applyP (p : ℕ) (p2 : 2≤p) (big : 1+p≤D) (extra : BKWSevenThreshold.totalAllowed D 1 p)
        (mad : BKWSevenDensity.madLE G (BKWSevenThreshold.numerator 1 p) (BKWSevenThreshold.q p)) :=
      (BKWTheoremSeven.theorem_7b_total G V E deg.le (by decide : 0<1) p2 big extra mad hv he).imp (fun _ x => x.2)
    rcases cond with ⟨six,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact applyP (D-1) (by omega) (by omega) (Or.inl (by omega)) h
    · exact applyP 3 (by decide) (by decide) (by decide) (BKWSevenDensity.hereditary_ratio G h (by decide) (by decide))
    · exact applyP 2 (by decide) (by decide) (by decide) (BKWSevenDensity.hereditary_ratio G h (by decide) (by decide))

end MathPapers.Combinatorics.BKWSevenChoice
