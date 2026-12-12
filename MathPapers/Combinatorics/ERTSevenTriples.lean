import MathPapers.Combinatorics.ATColorPartitions

/-! Erdős–Rubin–Taylor's seven triples, in the order of the diagram on
p. 129. Fin 7 labels are converted to its printed colours 1 through 7. -/
namespace MathPapers.Combinatorics.ERTSevenTriples

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice
open BKWRegularLists BKWSquareBadLists BKWCompleteBipartite BKWSectionSevenQuestions
variable {t : ℕ}

def line : Fin 7 → List (Fin 7) :=
  ![[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]

set_option maxRecDepth 8192 in
theorem monochrome : ∀ A : Finset (Fin 7), ∃ i,
    (∀ x ∈ line i, x ∈ A) ∨ ∀ x ∈ line i, x ∉ A := by decide

def row (i : Fin 7) := (line i).map (fun x => x.val+1)

theorem row_obstruction (A : Finset ℕ) :
    ∃ i, (row i).toFinset ⊆ A ∨ Disjoint (row i).toFinset A := by
  obtain ⟨i,h|h⟩ := monochrome (univ.filter (fun x => x.val+1 ∈ A))
  · refine ⟨i,Or.inl ?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact (mem_filter.mp (h x hx)).2
  · refine ⟨i,Or.inr (disjoint_left.mpr ?_)⟩
    intro z hz hzA
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact h x hx (mem_filter.mpr ⟨mem_univ _,hzA⟩)

def repeatRow (i : Fin t) := if h : i.val < 7 then row ⟨i.val,h⟩ else row 0

theorem repeat_size (i : Fin t) : (repeatRow i).toFinset.card = 3 := by
  have sizes : ∀ i, (row i).toFinset.card = 3 := by decide
  unfold repeatRow
  split <;> apply sizes

theorem first_seven (h : 7 ≤ t) (i : Fin 7) : repeatRow (Fin.castLE h i) = row i := by
  simp [repeatRow,i.isLt]

def vertices (t : ℕ) : Input (t+t) ℕ := joinRows repeatRow repeatRow

theorem nonchoosable (h : 7 ≤ t) : ¬∃ v, vertexLegal (graph t t) (vertices t) v := by
  intro valid
  obtain ⟨A,l,r⟩ := (split_iff repeatRow repeatRow).1 valid
  obtain ⟨i,sub|dis⟩ := row_obstruction A
  · obtain ⟨x,mem,out⟩ := r (Fin.castLE h i)
    exact out (sub (List.mem_toFinset.mpr (first_seven h i ▸ mem)))
  · obtain ⟨x,mem,inside⟩ := l (Fin.castLE h i)
    exact disjoint_left.mp dis (List.mem_toFinset.mpr (first_seven h i ▸ mem)) inside

theorem total_obstruction (h : 7 ≤ t) :
    let V := addBase t (vertices t)
    let E := palette (t*t) t
    (∀ x, (V.get x).toFinset.card = t+3) ∧ (∀ e, (E.get e).toFinset.card = t) ∧
      ¬∃ z, totalLegal (graph t t) V E z := by
  refine ⟨fun x => ?_,fun e => by rw [palette_get,card_range],?_⟩
  · rw [base_card]
    congr 1
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · change ((joinRows _ _).get (left t i)).toFinset.card = _
      rw [left_row,repeat_size]
    · change ((joinRows _ _).get (right t j)).toFinset.card = _
      rw [right_row,repeat_size]
  · intro ok
    obtain ⟨v,hv⟩ := (fixed_iff (graph t t) degree (bipartite ..) _ _ (range t)
      (card_range t) (fun e => palette_get e t)).1 ok
    exact nonchoosable h (recover_vertex _ _ _ hv)

theorem vertex_budget_mono (G : Multi n m) {u v e : ℕ} (h : mixedChoosable G u e) (le : u ≤ v) :
    mixedChoosable G v e := fun V E hv he => h V E (fun x => le.trans (hv x)) he

theorem exact_three_four (h : 3 ≤ t) (upper : t ≤ 4) (v : ℕ) :
    mixedChoosable (graph t t) v t ↔ t+3 ≤ v := by
  constructor
  · intro ok
    by_contra! less
    have := (surplus_two_iff t).1 (vertex_budget_mono _ ok (by omega))
    omega
  · intro le
    exact vertex_budget_mono _ (ATColorPartitions.square_total (by omega) (by change t+t ≤ 8; omega)) le

theorem exact_seven_eight (h : 7 ≤ t) (upper : t ≤ 8) (v : ℕ) :
    mixedChoosable (graph t t) v t ↔ t+4 ≤ v := by
  constructor
  · intro ok
    by_contra! less
    obtain ⟨hv,he,bad⟩ := total_obstruction h
    exact bad (ok _ _ (fun x => (by omega : v ≤ t+3).trans (hv x).ge) (fun e => (he e).ge))
  · intro le
    exact vertex_budget_mono _ (ATColorPartitions.square_total (by omega) (by change t+t ≤ 16; omega)) le

example : row 4 = [5,6,1] ∧ row 6 = [7,1,3] := by decide

end MathPapers.Combinatorics.ERTSevenTriples
