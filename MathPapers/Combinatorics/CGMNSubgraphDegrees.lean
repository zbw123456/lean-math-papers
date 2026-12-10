import MathPapers.Combinatorics.CGMNSubgraphGap
import MathPapers.Combinatorics.CGMNReplacementDegrees

/-! Degree accounting on retained endpoint rows. A private vertex in F_T
has degree t. A terminal without its connector has degree t−1. Retaining
an additional isolated vertex gives degree zero without changing the gap. -/
namespace MathPapers.Combinatorics.CGMNSubgraphDegrees

open Finset BKWCut CGMNReplacement CGMNBlockTransfer CGMNReplacementDegrees
open CGMNPartialTrace CGMNSubdivision CGMNSubgraphRows CGMNSubdivisionSupport CGMNSubgraphObstruction
variable {b m t : ℕ} {G : Multi b m} {s : Numbering G t} {H : SimpleGraph (Fin b)}
variable {M : Model H} {S : Part G s}

noncomputable def namedStar (S : Part G s) (v : Vertex b t) : Finset (Edge b m t) := by
  classical exact S.edges.filter (atVertex G s v)

theorem row_mem_star (S : Part G s) (v : Vertex b t) (hv : v ∈ S.vertices)
    (e : Edge b m t) (he : e ∈ S.edges) :
    idOf S.edges e he ∈ star (rows S) (idOf S.vertices v hv) ↔ atVertex G s v e := by
  simp only [BKWCut.star,mem_filter,mem_univ,true_and,BKWCut.incident,first_row,second_row,
    idOf,Equiv.apply_eq_iff_eq,Subtype.mk.injEq,atVertex,eq_comm]

theorem row_degree (S : Part G s) (v : Vertex b t) (hv : v ∈ S.vertices) :
    (star (rows S) (idOf _ v hv)).card = (namedStar S v).card := by
  classical
  let f := (codes S.edges).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have f_apply (e) (he : e ∈ S.edges) : f (idOf _ e he) = e := by
    change ((codes S.edges).symm (codes S.edges ⟨e,he⟩)).val = e
    simp
  have eq : (star (rows S) (idOf _ v hv)).map f = namedStar S v := by
    ext e
    constructor
    · intro he
      obtain ⟨k,hk,rfl⟩ := mem_map.mp he
      obtain ⟨⟨a,ha⟩,rfl⟩ := (codes S.edges).surjective k
      rw [show f (codes S.edges ⟨a,ha⟩) = a from f_apply ..]
      exact mem_filter.mpr ⟨ha,(row_mem_star S v hv a ha).mp hk⟩
    · intro he
      obtain ⟨ha,inc⟩ := mem_filter.mp he
      exact mem_map.mpr ⟨idOf _ e ha,(row_mem_star S v hv e ha).mpr inc,f_apply ..⟩
  rw [←eq,card_map]

theorem private_degree (h : Contains M S) {x : Fin b} (hx : OnModel M x) (i : Fin (t-1)) :
    (star (rows S) (idOf _ (priv x i) (keep_vertex h _ hx))).card = t := by
  classical
  rw [row_degree]
  have eq : namedStar S (priv x i) = localStar G s (priv x i) := by
    ext e
    simp only [namedStar,localStar,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro he
    obtain ⟨j,rfl⟩ := (private_incidence G s x i _).mp he
    exact keep_inner h hx i j
  rw [eq,← star_card, replacement_regular G s (by have := i.isLt; omega)]

theorem missing_connector_degree (h : Contains M S) (p : Port b t) (hx : OnModel M p.1)
    (absent : Sum.inr (portEdge G s p) ∉ S.edges) :
    (star (rows S) (idOf _ (term p) (keep_vertex h _ hx))).card = t-1 := by
  classical
  rw [row_degree]
  let f := fun i : Fin (t-1) => (Sum.inl (p.1,i,p.2) : Edge b m t)
  have eq : namedStar S (term p) = univ.image f := by
    ext e
    constructor
    · intro he
      obtain ⟨kept,inc⟩ := mem_filter.mp he
      rcases (terminal_incidence G s p e).mp inc with ⟨i,rfl⟩ | rfl
      · exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
      · exact (absent kept).elim
    · rintro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨keep_inner h hx i p.2,Or.inr rfl⟩
  have inj : Function.Injective f := fun _ _ e => congrArg (fun q => q.2.1) (Sum.inl.inj e)
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem maximum_degree (h : Contains M S) (ht : 2 ≤ t) : BKWShannon.maxDegree (rows S) = t := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    obtain ⟨⟨v,hv⟩,rfl⟩ := (codes S.vertices).surjective k
    rw [show codes S.vertices ⟨v,hv⟩ = idOf _ v hv from rfl,row_degree]
    have sub : namedStar S v ⊆ localStar G s v :=
      fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    exact (card_le_card sub).trans_eq ((star_card G s v).symm.trans (replacement_regular G s (by omega) _))
  · let i : Fin (t-1) := ⟨0,by omega⟩
    exact (private_degree h (branch_on M 0) i).symm.le.trans (le_sup (f := fun z => (BKWCut.star (rows S) z).card) (mem_univ _))

theorem core_no_isolates (G : Multi b m) (s : Numbering G t) (M : Model H) (ht : 2 ≤ t)
    (v) : 0 < (star (rows (core G s M)) v).card := by
  let S := core G s M
  obtain ⟨⟨⟨x,i | j⟩,hv⟩,rfl⟩ := (codes S.vertices).surjective v
  · have hx : OnModel M x := (core_vertex M _).mp hv
    exact (by omega : 0 < t).trans_eq (private_degree (core_contains G s M) hx i).symm
  · have hx : OnModel M x := (core_vertex M _).mp hv
    let i : Fin (t-1) := ⟨0,by omega⟩
    let e := (Sum.inl (x,i,j) : Edge b m t)
    have he : e ∈ S.edges := keep_inner (core_contains G s M) hx i j
    exact card_pos.mpr ⟨idOf S.edges e he,(row_mem_star S (term (x,j)) hv e he).mpr (Or.inr rfl)⟩

def addVertices (S : Part G s) (A : Finset (Vertex b t)) : Part G s where
  vertices := S.vertices ∪ A
  edges := S.edges
  first e he := mem_union_left _ (S.first e he)
  second e he := mem_union_left _ (S.second e he)

theorem add_contains (h : Contains M S) (A : Finset (Vertex b t)) : Contains M (addVertices S A) :=
  ⟨h.1.trans subset_union_left,h.2⟩

theorem added_isolated (S : Part G s) (A : Finset (Vertex b t)) (v : Vertex b t)
    (fresh : v ∉ S.vertices) (included : v ∈ A) :
    (star (rows (addVertices S A)) (idOf _ v (mem_union_right _ included))).card = 0 := by
  classical
  rw [row_degree,card_eq_zero]
  apply eq_empty_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨kept,inc⟩ := mem_filter.mp he
  rcases inc with rfl | rfl
  · exact fresh (S.first e kept)
  · exact fresh (S.second e kept)

end MathPapers.Combinatorics.CGMNSubgraphDegrees
