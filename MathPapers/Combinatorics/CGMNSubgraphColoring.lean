import MathPapers.Combinatorics.CGMNReplacementBounds

/-! Restrictions of ordinary and list total colourings to subgraphs given
by injections of vertices and of edge rows preserving the stored endpoints. -/
namespace MathPapers.Combinatorics.CGMNSubgraphColoring

open BKWCut BKWTotalColoring BKWSevenChoice BKWVariableLists CGMNReplacementBounds
variable {n m b q : ℕ} {G : Multi n m} {H : Multi b q}

structure Embedding (G : Multi n m) (H : Multi b q) where
  vertex : Fin n ↪ Fin b
  edge : Fin m ↪ Fin q
  first : ∀ e, vertex (G.first.get e) = H.first.get (edge e)
  second : ∀ e, vertex (G.second.get e) = H.second.get (edge e)

theorem map_linked (f : Embedding G H) {x y} (h : BKWVertexGraph.linked G x y) :
    BKWVertexGraph.linked H (f.vertex x) (f.vertex y) := by
  obtain ⟨e,he⟩ := h
  exact ⟨f.edge e,by simpa only [← f.first,← f.second,f.vertex.injective.eq_iff] using he⟩

theorem map_touch (f : Embedding G H) {e g} (h : touch G e g) : touch H (f.edge e) (f.edge g) := by
  simpa only [touch,incident,← f.first,← f.second,f.vertex.injective.eq_iff] using h

def pull {a d} {C : Type*} (i : Fin a ↪ Fin d) (v : Vector C d) : Vector C a :=
  Vector.ofFn fun x => v.get (i x)

theorem pull_get {a d} {C : Type*} (i : Fin a ↪ Fin d) (v : Vector C d) (x) :
    (pull i v).get x = v.get (i x) := by simp [pull,Vector.get]

theorem restrict_legal (f : Embedding G H) {C : Type*} {V : Input b C} {E : Input q C} {w}
    (ok : totalLegal H V E w) :
    totalLegal G (pull f.vertex V) (pull f.edge E) (pull f.vertex w.1,pull f.edge w.2) := by
  rcases ok with ⟨⟨listedV,adj⟩,⟨listedE,star⟩,inc⟩
  refine ⟨⟨fun x => ?_,fun x y h => ?_⟩,⟨fun e => ?_,fun e g h eq => ?_⟩,fun e => ?_⟩
  · simpa only [pull_get] using listedV (f.vertex x)
  · simpa only [pull_get] using adj _ _ (map_linked f h)
  · simpa only [pull_get] using listedE (f.edge e)
  · exact f.edge.injective (star _ _ (map_touch f h) (by simpa only [pull_get] using eq))
  · simpa only [pull_get, f.first, f.second] using inc (f.edge e)

noncomputable def fill {a d} (i : Fin a ↪ Fin d) (v : Input a ℕ) (k : ℕ) : Input d ℕ :=
  open Classical in Vector.ofFn fun x => if h : ∃ y, i y = x then v.get h.choose else List.range k

theorem fill_at {a d} (i : Fin a ↪ Fin d) (v : Input a ℕ) (k) (y) :
    (fill i v k).get (i y) = v.get y := by
  classical
  have found : ∃ z, i z = i y := ⟨y,rfl⟩
  simp [fill,Vector.get,found,i.injective found.choose_spec]

theorem pull_fill {a d} (i : Fin a ↪ Fin d) (v : Input a ℕ) (k : ℕ) : pull i (fill i v k) = v := by
  apply Vector.ext
  intro j hj
  change (pull i (fill i v k)).get ⟨j,hj⟩ = v.get ⟨j,hj⟩
  rw [pull_get,fill_at]

theorem fill_size {a d} (i : Fin a ↪ Fin d) (v : Input a ℕ) (k : ℕ)
    (size : ∀ x, k ≤ (v.get x).toFinset.card) (x) : k ≤ ((fill i v k).get x).toFinset.card := by
  classical
  by_cases found : ∃ y, i y = x
  · obtain ⟨y,rfl⟩ := found
    rw [fill_at]
    exact size y
  · have eq : (List.range k).toFinset = Finset.range k := by ext; simp
    simp [fill,Vector.get,found,eq]

theorem choose_mono (f : Embedding G H) {k} (h : totalChoosable H k) : totalChoosable G k := by
  intro V E hv he
  obtain ⟨w,ok⟩ := h (fill f.vertex V k) (fill f.edge E k) (fill_size _ _ _ hv) (fill_size _ _ _ he)
  exact ⟨_,by simpa only [pull_fill] using restrict_legal f ok⟩

theorem pull_palette {a d} (i : Fin a ↪ Fin d) (k) : pull i (palette d k) = palette a k := by
  apply Vector.ext
  intro j hj
  simp [pull,palette,Vector.get]

theorem ordinary_mono (f : Embedding G H) {k} (h : ordinaryColorable H k) : ordinaryColorable G k := by
  obtain ⟨w,ok⟩ := h
  exact ⟨_,by simpa only [pull_palette] using restrict_legal f ok⟩

end MathPapers.Combinatorics.CGMNSubgraphColoring
