import MathPapers.Combinatorics.BKWSixCutsInduction

/-! Find a cut of size zero or one by computing components after deleting
at most one input edge. The search also works on disconnected multigraphs. -/
namespace MathPapers.Combinatorics.BKWCutSearch
open BKWCut BKWRegularize BKWVertexGraph BKWSixRemainder BKWSixCutsInduction
variable {n m : ℕ}

def remove (f : Option (Fin m)) := Vector.ofFn fun e => decide (f = some e)

def piece (G : Multi n m) (f : Option (Fin m)) (x : Fin n) :=
  component (remaining G (remove f)) Finset.univ x

def side (T : Nodes n) (x : Fin n) := decide (x ∈ T)

theorem cut_mem (G : Multi n m) (f : Option (Fin m)) (x) {e}
    (mem : e ∈ BKWTutteGadget.cutEdges G (side (piece G f x))) : f = some e := by
  apply Classical.byContradiction
  intro ne
  let F := remove f
  let H := remaining G F
  have off : F.get e = false := by simp [F,remove,row_get,ne]
  have edge : linked H (G.first.get e) (G.second.get e) := by
    refine ⟨index F e off,Or.inl ⟨?_,?_⟩⟩ <;> simp [H,remaining,row_get,row_index]
  have cl := (component_spec H Finset.univ (Finset.mem_univ x)).2.2
  have eq : G.first.get e ∈ piece G f x ↔ G.second.get e ∈ piece G f x :=
    ⟨fun h => cl _ h _ (Finset.mem_univ _) edge, fun h => cl _ h _ (Finset.mem_univ _) (swap H edge)⟩
  exact (Finset.mem_filter.mp mem).2 (by simp only [side,decide_eq_decide,eq])

def cuts (G : Multi n m) :=
  ((none :: (List.finRange m).map some).flatMap (fun f => (List.finRange n).map (piece G f))).find?
    (fun T => decide (T ≠ Finset.univ))

theorem found (G : Multi n m) {T} (h : cuts G = some T) :
    (∀ b, ∃ x, side T x = b) ∧ (BKWTutteGadget.cutEdges G (side T)).card ≤ 1 := by
  have mem := List.mem_of_find?_eq_some h
  obtain ⟨f,_,xs⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp xs
  have off : piece G f x ≠ Finset.univ := of_decide_eq_true (List.find?_some (p := fun T : Nodes n => decide (T ≠ Finset.univ)) h)
  have ins : x ∈ piece G f x := (component_spec _ _ (Finset.mem_univ x)).1
  obtain ⟨y,hy⟩ : ∃ y, y ∉ piece G f x := by
    by_contra! every; exact off (Finset.eq_univ_of_forall every)
  constructor
  · intro b; cases b
    · exact ⟨y,by simp [side,hy]⟩
    · exact ⟨x,by simp [side,ins]⟩
  · apply Finset.card_le_one.mpr
    intro e he g hg
    exact Option.some.inj ((cut_mem G f x he).symm.trans (cut_mem G f x hg))

theorem exhaustive (G : Multi n m) (empty : cuts G = none) : ¬splittable G := by
  rintro ⟨s,both,one⟩
  let C := BKWTutteGadget.cutEdges G s
  obtain ⟨f,hf⟩ : ∃ f : Option (Fin m), ∀ e ∈ C, f = some e := by
    by_cases h : C.Nonempty
    · obtain ⟨g,gg⟩ := h
      exact ⟨some g, fun e he => congrArg some (Finset.card_le_one.mp one g gg e he)⟩
    · exact ⟨none, fun e he => (h ⟨e,he⟩).elim⟩
  obtain ⟨x,hx⟩ := both true
  obtain ⟨y,hy⟩ := both false
  let F := remove f
  let H := remaining G F
  have preserved {u v} (h : linked H u v) : s u = s v := by
    obtain ⟨i,ep⟩ := h
    let e := row F i
    have same : s (G.first.get e) = s (G.second.get e) := by
      apply Classical.byContradiction
      intro diff
      have eq := hf e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff⟩)
      have off := is_remaining F i
      change F.get e = false at off
      simp [F,remove,row_get,eq] at off
    simp only [H,remaining,row_get,Function.comp_apply] at ep
    rcases ep with ⟨a,b⟩ | ⟨a,b⟩
    · exact (congrArg s a).symm.trans (same.trans (congrArg s b))
    · exact (congrArg s b).symm.trans (same.symm.trans (congrArg s a))
  have px := (component_spec H Finset.univ (Finset.mem_univ x)).1
  let K := Finset.univ.filter fun z => s z = true
  have sub : piece G f x ⊆ K := connected_subset H (component_connected H _ _) (Finset.subset_univ _)
    ⟨x,px,by simp [K,hx]⟩ (fun a ha b _ ab => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(preserved ab).symm.trans (Finset.mem_filter.mp ha).2⟩)
  have small : piece G f x ≠ Finset.univ := fun eq => by
    have yy := (Finset.mem_filter.mp (sub (eq ▸ Finset.mem_univ y))).2
    simp [hy] at yy
  have fm : f ∈ none :: (List.finRange m).map some := by cases f <;> simp
  have no := List.find?_eq_none.mp empty (piece G f x)
    (List.mem_flatMap.mpr ⟨f,fm,List.mem_map.mpr ⟨x,by simp,rfl⟩⟩)
  exact no (decide_eq_true small)

end MathPapers.Combinatorics.BKWCutSearch
