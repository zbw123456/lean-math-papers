import MathPapers.Combinatorics.CGMNSubgraphRows

/-! The subgraph F_T contains complete blocks on all vertices used by the
subdivision, and exactly the connectors used by its paths. If the base
has parallel copies, choose the least row index for each path edge. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionSupport

open Finset BKWCut CGMNReplacement CGMNPartialTrace CGMNSubdivision CGMNSubgraphRows
variable {b m t : ℕ} {G : Multi b m} {s : Numbering G t} {H : SimpleGraph (Fin b)}

def IsConnector (G : Multi b m) (M : Model H) (e : Fin m) :=
  (∃ p, BKWSevenCycles.key G e ∈ edgeSet M p) ∧
  ∀ f, BKWSevenCycles.key G f = BKWSevenCycles.key G e → e ≤ f

def IsRow (G : Multi b m) (M : Model H) : Edge b m t → Prop
  | .inl (x,_,_) => OnModel M x
  | .inr e => IsConnector G M e

theorem connector_ends (M : Model H) (e : Fin m) (h : IsConnector G M e) :
    OnModel M (G.first.get e) ∧ OnModel M (G.second.get e) := by
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨a,b⟩ := mem_steps_endpoints _ _ _ (List.mem_toFinset.mp hp)
  exact ⟨⟨p,a⟩,⟨p,b⟩⟩

noncomputable def core (G : Multi b m) (s : Numbering G t) (M : Model H) : Part G s := by
  classical
  refine ⟨univ.filter (fun v => OnModel M v.1),univ.filter (IsRow G M),?_,?_⟩
  · intro e he
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases e with ⟨x,i,j⟩ | e
    · exact (mem_filter.mp he).2
    · exact (connector_ends M e (mem_filter.mp he).2).1
  · intro e he
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases e with ⟨x,i,j⟩ | e
    · exact (mem_filter.mp he).2
    · exact (connector_ends M e (mem_filter.mp he).2).2

theorem core_vertex (M : Model H) (v : Vertex b t) :
    v ∈ (core G s M).vertices ↔ OnModel M v.1 := by classical simp [core]

theorem core_edge (M : Model H) (e : Edge b m t) :
    e ∈ (core G s M).edges ↔ IsRow G M e := by classical simp [core]

def Contains (M : Model H) (S : Part G s) :=
  (core G s M).vertices ⊆ S.vertices ∧ (core G s M).edges ⊆ S.edges

theorem core_contains (G : Multi b m) (s : Numbering G t) (M : Model H) : Contains M (core G s M) :=
  ⟨Subset.rfl,Subset.rfl⟩

theorem row_along (G : Multi b m) (M : Model H)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y)
    (p : Pair) {x y pre suf} (split : nodes M p = pre ++ x :: y :: suf) :
    ∃ e, IsConnector G M e ∧ BKWSevenCycles.key G e = s(x,y) := by
  have adj := List.chain'_iff_forall_rel_of_append_cons_cons.mp (M.chain p) split
  obtain ⟨e,he⟩ := lift adj
  have old : BKWSevenCycles.key G e = s(x,y) := Sym2.eq_iff.mpr he
  let A := univ.filter (fun f => BKWSevenCycles.key G f = s(x,y))
  have ne : A.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,old⟩⟩
  let f := A.min' ne
  have eq := (mem_filter.mp (A.min'_mem ne)).2
  refine ⟨f,⟨⟨p,eq ▸ mem_edgeSet_of_split M p pre suf x y split⟩,?_⟩,eq⟩
  intro i hi
  exact A.min'_le i (mem_filter.mpr ⟨mem_univ _,hi.trans eq⟩)

theorem one_connector (M : Model H) {e f : Fin m} (he : IsConnector G M e)
    (hf : IsConnector G M f) (eq : BKWSevenCycles.key G e = BKWSevenCycles.key G f) : e = f :=
  le_antisymm (he.2 _ eq.symm) (hf.2 _ eq)

end MathPapers.Combinatorics.CGMNSubdivisionSupport
