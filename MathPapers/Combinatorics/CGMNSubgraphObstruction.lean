import MathPapers.Combinatorics.CGMNSubdivisionSupport

/-! A total colouring of a subgraph containing F_T gives precisely the
block and connector data used by the four-branch obstruction. -/
namespace MathPapers.Combinatorics.CGMNSubgraphObstruction

open Finset BKWCut BKWTotalColoring BKWVariableLists CGMNReplacement CGMNBlockTransfer
open CGMNPartialTrace CGMNSubdivision CGMNSubgraphRows CGMNSubdivisionSupport
open CGMNBadAssignment CGMNBlockPalette
variable {b m t : ℕ} {G : Multi b m} {s : Numbering G t} {H : SimpleGraph (Fin b)}
variable {M : Model H} {S : Part G s}

theorem keep_vertex (h : Contains M S) (v : Vertex b t) (hx : OnModel M v.1) : v ∈ S.vertices :=
  h.1 ((core_vertex M v).mpr hx)

theorem keep_inner (h : Contains M S) {x : Fin b} (hx : OnModel M x) (i : Fin (t-1)) (j : Fin t) :
    (Sum.inl (x,i,j) : Edge b m t) ∈ S.edges := h.2 ((core_edge M _).mpr hx)

def block {P : Fin b → Finset ℕ} {Q : Fin m → Finset ℕ}
    (h : Contains M S) (z : Paint S (fun v => P v.1) (CGMNChainPropagation.edgeList P Q))
    (x : Fin b) (hx : OnModel M x) : Common t (P x) := by
  let inner := fun i j => (Sum.inl (x,i,j) : Edge b m t)
  refine ⟨fun i => z.v (priv x i) (keep_vertex h _ hx),fun j => z.v (term (x,j)) (keep_vertex h _ hx),
    fun i j => z.w (inner i j) (keep_inner h hx i j),fun _ => z.vm _ _,fun _ => z.vm _ _,
    fun _ _ => z.wm _ _,fun i j => z.adjacent (inner i j) (keep_inner h hx i j),fun i j => z.incident _ (keep_vertex h _ hx) (inner i j) (keep_inner h hx i j) (Or.inl rfl),
    fun i j => z.incident _ (keep_vertex h _ hx) (inner i j) (keep_inner h hx i j) (Or.inr rfl),?_,?_⟩
  · intro i j k eq
    have same := z.star (priv x i) (inner i j) (keep_inner h hx i j) (inner i k) (keep_inner h hx i k) (Or.inl rfl) (Or.inl rfl) eq
    exact congrArg (fun u => u.2.2) (Sum.inl.inj same)
  · intro j i k eq
    have same := z.star (term (x,j)) (inner i j) (keep_inner h hx i j) (inner k j) (keep_inner h hx k j) (Or.inr rfl) (Or.inr rfl) eq
    exact congrArg (fun u => u.2.1) (Sum.inl.inj same)

theorem fits {P : Fin b → Finset ℕ} {Q : Fin m → Finset ℕ}
    (h : Contains M S) (z : Paint S (fun v => P v.1) (CGMNChainPropagation.edgeList P Q))
    (p : Port b t) (hx : OnModel M p.1) (e : Fin m) (he : Sum.inr e ∈ S.edges)
    (inc : atVertex G s (term p) (.inr e)) : compatible (block h z p.1 hx) p.2 (z.w (.inr e) he) := by
  refine ⟨z.incident _ (keep_vertex h _ hx) _ he inc,fun i eq => ?_⟩
  exact Sum.noConfusion (z.star (term p) (.inr e) he (.inl (p.1,i,p.2)) (keep_inner h hx i p.2)
    inc (Or.inr rfl) eq)

theorem trace (h : Contains M S) (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y)
    (z : Paint S (fun v => blockP t M v.1) (CGMNChainPropagation.edgeList (blockP t M) (edgeP t G M))) :
    Nonempty (CGMNPartialTrace.Trace t M) := by
  refine ⟨⟨block h z,fun p a b pre suf split => ?_⟩⟩
  obtain ⟨e,selected,key⟩ := row_along G M lift p split
  have he := h.2 ((core_edge M (.inr e)).mpr selected)
  have both := connector_ends M e selected
  have l := fits h z (firstPort G s e) both.1 e he (Or.inl rfl)
  have r := fits h z (secondPort G s e) both.2 e he (Or.inr rfl)
  change s(G.first.get e,G.second.get e) = s(a,b) at key
  have el := edge_on t G M p e (key ▸ mem_edgeSet_of_split M p pre suf a b split)
  have mem : z.w (.inr e) he ∈ edgeP t G M e := z.wm (.inr e) he
  refine ⟨z.w (.inr e) he,el ▸ mem,?_⟩
  have fl : Allows M (block h z) (G.first.get e) (z.w (.inr e) he) :=
    ⟨both.1,(firstPort G s e).2,l⟩
  have fr : Allows M (block h z) (G.second.get e) (z.w (.inr e) he) :=
    ⟨both.2,(secondPort G s e).2,r⟩
  rcases Sym2.eq_iff.mp key with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨fl,fr⟩
  · exact ⟨fr,fl⟩

theorem bad_lists (h : Contains M S) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) :
    ∃ (V : Input S.vertices.card ℕ) (E : Input S.edges.card ℕ),
      (∀ v, (V.get v).toFinset.card = t+1) ∧ (∀ e, (E.get e).toFinset.card = t+1) ∧
      ¬∃ w, totalLegal (rows S) V E w := by
  let P := blockP t M
  let Q := edgeP t G M
  let L := fun (v : Vertex b t) => P v.1
  let E := CGMNChainPropagation.edgeList (t := t) P Q
  refine ⟨lists S.vertices L,lists S.edges E,list_size _ _ _ (fun x _ => block_size t M x.1),
    list_size _ _ _ ?_,?_⟩
  · rintro (⟨x,i,j⟩ | e) _
    · exact block_size t M x
    · exact edge_size t G M e
  · rintro ⟨w,ok⟩
    obtain ⟨z⟩ := read S L E ok
    obtain ⟨T⟩ := trace h lift z
    exact impossible ht T

end MathPapers.Combinatorics.CGMNSubgraphObstruction
