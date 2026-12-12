import MathPapers.Combinatorics.HMTCorollaryThree

/-! Symmetric-size HMT witnesses and the endpoint-table mixed-list obstruction with a fixed edge palette. -/
namespace MathPapers.Combinatorics.HMTSquareWitness
open Finset HMTPartitionLayers HMTMinimalPalette HMTRecurrenceRows HMTRecurrenceConstruction HMTCorollaryThree
open BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWCompleteBipartite
open BKWCounterPalettes BKWRegularLists BKWSquareBadLists BKWSectionSevenQuestions

def width : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | k+3 => (k+3)*width (k+1)+2^(k+2)

def assignment (leftSide : Bool) : (k : ℕ) → Fin (width k) → Finset ℕ
  | 0 => fun _ => ∅
  | 1 => fun _ => {0}
  | 2 => triangle
  | k+3 => rows (k+2) leftSide (assignment leftSide (k+1))

theorem square_rows (k : ℕ) : listsOfSize (assignment true k) (assignment false k) k ∧
    ¬ hits (assignment true k) (assignment false k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      refine ⟨⟨by decide,by decide⟩,?_⟩
      rintro ⟨_,h,_⟩
      simpa [assignment] using h ⟨0,by decide⟩
    | 1 =>
      refine ⟨⟨by decide,by decide⟩,?_⟩
      rintro ⟨A,h,j⟩
      have inside : 0 ∈ A := by simpa [assignment] using h ⟨0,by decide⟩
      have outside : 0 ∉ A := by simpa [assignment] using j ⟨0,by decide⟩
      exact outside inside
    | 2 => exact ⟨⟨triangle_size,triangle_size⟩,triangle_bad⟩
    | q+3 =>
      obtain ⟨sz,bad⟩ := ih (q+1) (by omega)
      exact ⟨sizes _ _ sz,non_hits (q+2) _ _ bad⟩

def extend (leftSide : Bool) (k t : ℕ) (v : Fin t) : List ℕ :=
  (if h : v.val < width k then assignment leftSide k ⟨v.val,h⟩ else range k).sort (·≤·)

theorem extend_size (leftSide : Bool) (k t : ℕ) (v : Fin t) : (extend leftSide k t v).toFinset.card = k := by
  simp only [extend,sort_toFinset]
  split
  · cases leftSide with
    | false => exact (square_rows k).1.2 _
    | true => exact (square_rows k).1.1 _
  · exact card_range _

theorem extend_old {k t} (leftSide : Bool) (h : width k ≤ t) (v : Fin (width k)) :
    (extend leftSide k t (Fin.castLE h v)).toFinset = assignment leftSide k v := by
  simp [extend,v.isLt]

def vertexRows (k t : ℕ) := joinRows (extend true k t) (extend false k t)

theorem vertex_size (k t) (x : Fin (t+t)) : ((vertexRows k t).get x).toFinset.card = k := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · change ((joinRows _ _).get (left t i)).toFinset.card = _
    rw [left_row,extend_size]
  · change ((joinRows _ _).get (right t j)).toFinset.card = _
    rw [right_row,extend_size]

theorem vertex_bad {k t} (h : width k ≤ t) : ¬∃ v, vertexLegal (graph t t) (vertexRows k t) v := by
  intro valid
  obtain ⟨A,l,r⟩ := (split_iff (extend true k t) (extend false k t)).1 valid
  apply (square_rows k).2
  refine ⟨A,fun i => ?_,fun j => ?_⟩
  · obtain ⟨z,hz,inside⟩ := l (Fin.castLE h i)
    exact ⟨z,extend_old true h i ▸ List.mem_toFinset.mpr hz,inside⟩
  · obtain ⟨z,hz,out⟩ := r (Fin.castLE h j)
    exact ⟨z,extend_old false h j ▸ List.mem_toFinset.mpr hz,out⟩

theorem total_witness {k t} (h : width k ≤ t) :
    let V := addBase t (vertexRows k t)
    let E := palette (t*t) t
    (∀ x, (V.get x).toFinset.card=t+k) ∧ (∀ e, (E.get e).toFinset.card=t) ∧
      ¬∃ z, totalLegal (graph t t) V E z := by
  refine ⟨fun x => by rw [base_card,vertex_size],fun e => by rw [palette_get,card_range],?_⟩
  intro ok
  obtain ⟨v,legal⟩ := (fixed_iff (graph t t) degree (bipartite ..) _ _ (range t)
    (card_range t) (fun e => palette_get e t)).1 ok
  exact vertex_bad h (recover_vertex _ _ _ legal)

theorem surplus_obstruction {k t} (h : width k ≤ t) : ¬mixedChoosable (graph t t) (t+k) t := by
  intro all
  obtain ⟨hv,he,bad⟩ := total_witness h
  exact bad (all _ _ (fun x => (hv x).ge) (fun e => (he e).ge))

theorem four_surplus {t : ℕ} (size : 20 ≤ t) : ¬mixedChoosable (graph t t) (t+4) t :=
  surplus_obstruction size

theorem six_surplus {t : ℕ} (size : 152 ≤ t) : ¬mixedChoosable (graph t t) (t+6) t :=
  surplus_obstruction size

end MathPapers.Combinatorics.HMTSquareWitness
