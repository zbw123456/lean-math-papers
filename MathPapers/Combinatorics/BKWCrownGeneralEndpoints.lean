import MathPapers.Combinatorics.BKWCrownGeneralGraph
import MathPapers.Combinatorics.BKWCrownGeneralGrid
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Read independent vertex and edge lists in the square coordinates. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralEndpoints

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWCrownGeneralGrid BKWCrownGeneralGraph

abbrev Objects (n : ℕ) := Vertex n ⊕ Edge n

variable {n : ℕ}

def vertex (x : Vertex n) : Cell n :=
  (finSumFinEquiv.symm x : Shore n ⊕ Shore n).elim left right

@[simp]
theorem vertex_L (i : Shore n) : vertex (L i) = left i := by
  unfold vertex L
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem vertex_R (i : Shore n) : vertex (R i) = right i := by
  unfold vertex R
  rw [Equiv.symm_apply_apply]
  rfl

def slot : Objects n → Cell n := Sum.elim vertex (fun e => entry (row e) (col e))

theorem vertex_injective : Function.Injective (vertex (n := n)) := by
  intro x y
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv (m := n+1) (n := n+1)).surjective x <;>
    obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m := n+1) (n := n+1)).surjective y <;>
    simp only [vertex,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,left,right,entry,
      Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,Equiv.apply_eq_iff_eq,and_self] <;> simp

theorem separate (x : Vertex n) (e : Edge n) : vertex x ≠ entry (row e) (col e) := by
  obtain ⟨i|j,rfl⟩ := (finSumFinEquiv (m := n+1) (n := n+1)).surjective x
  · change vertex (L i) ≠ _
    rw [vertex_L]
    intro h
    obtain ⟨a,b⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact off e (a.symm.trans b)
  · change vertex (R j) ≠ _
    rw [vertex_R]
    exact Sum.inl_ne_inr

theorem injective : Function.Injective (slot (n := n)) := by
  rintro (x|e) (y|f) h
  · exact congrArg Sum.inl (vertex_injective h)
  · exact (separate x f h).elim
  · exact (separate y e h.symm).elim
  · obtain ⟨a,b⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (unique a b)

variable {α : Type*} {c : Cell n → α}

theorem incident_ne (h : Good c) (x : Vertex n) (e : Edge n) (adj : incident (graph n) x e) :
    c (vertex x) ≠ c (entry (row e) (col e)) := by
  rw [incident,first,second] at adj
  rcases adj with rfl|rfl
  · rw [vertex_L]
    exact fun same => off e (h.1 (row e) same)
  · rw [vertex_R]
    have inj := (h.2.1 (col e)).ne (off e).symm
    simpa [column,off e] using inj

theorem edge_ne (h : Good c) (e f : Edge n) (ne : e ≠ f) (adj : touch (graph n) e f) :
    c (entry (row e) (col e)) ≠ c (entry (row f) (col f)) := by
  simp only [touch,incident,first,second,eq_L,eq_R,disjoint,Ne.symm (disjoint _ _),
    or_false,false_or] at adj
  intro same
  apply ne
  rcases adj with hr|hc
  · apply unique hr
    rw [hr] at same
    exact h.1 (row f) same
  · apply unique _ hc
    apply h.2.1 (col f)
    have ne' : row e ≠ col f := hc ▸ off e
    rw [hc] at same
    simpa [column,ne',off f] using same

theorem conflicts (h : Good c) (i j : Objects n) (adj : BKWSevenPaint.conflict (graph n) i j) :
    c (slot i) ≠ c (slot j) := by
  rcases i with x|e <;> rcases j with y|f
  · obtain ⟨e,he⟩ := adj
    simp only [first,second] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [slot,Sum.elim_inl,vertex_L,vertex_R] using h.2.2 _ _ (off e)
    · simpa only [slot,Sum.elim_inl,vertex_L,vertex_R] using (h.2.2 _ _ (off e)).symm
  · exact incident_ne h x f adj
  · exact (incident_ne h y e adj).symm
  · exact edge_ne h e f adj.1 adj.2

theorem realize (select : ∀ L : Cell n → Finset ℕ, (∀x, n+1 ≤ (L x).card) →
    ∃ c : Cell n → ℕ, (∀x, c x ∈ L x) ∧ Good c) : mixedChoosable (graph n) (n+1) (n+1) := by
  intro V E hv he
  have room (i : Objects n) : n+1 ≤ (BKWSevenPaint.lists V E i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  obtain ⟨T,large,old⟩ := BKWCubicPullback.extend_lists ⟨slot,injective⟩
    (fun i => (BKWSevenPaint.lists V E i).toFinset) (fun _ => n+1) room
  obtain ⟨c,mem,ok⟩ := select T large
  exact BKWCubicPullback.total_of_items (graph n) V E (fun i => c (slot i))
    (fun i => List.mem_toFinset.mp (old i ▸ mem (slot i))) (conflicts ok)

end MathPapers.Combinatorics.BKWCrownGeneralEndpoints
