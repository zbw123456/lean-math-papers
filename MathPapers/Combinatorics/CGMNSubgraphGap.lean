import MathPapers.Combinatorics.CGMNSubgraphObstruction
import MathPapers.Combinatorics.CGMNSubgraphColoring

/-! CGMN, §5, first paragraph (p. 9). Every subgraph of R_t(G) containing
F_T has ordinary total chromatic number t+1 and list total chromatic
number t+2. The upper bounds apply by restriction to retained entries. -/
namespace MathPapers.Combinatorics.CGMNSubgraphGap

open Finset BKWCut CGMNReplacement BKWSevenChoice BKWTotalColoring BKWVariableLists
open CGMNPartialTrace CGMNSubdivision CGMNSubgraphRows CGMNSubdivisionSupport
open CGMNReplacementBounds CGMNSubgraphColoring
variable {b m t : ℕ} {G : Multi b m} {s : Numbering G t} {H : SimpleGraph (Fin b)}
variable {M : Model H} {S : Part G s}

noncomputable def inclusion (S : Part G s) : Embedding (rows S) (graph G s) where
  vertex := (codes S.vertices).symm.toEmbedding.trans
    ((Function.Embedding.subtype _).trans (Fintype.equivFin (Vertex b t)).toEmbedding)
  edge := (codes S.edges).symm.toEmbedding.trans
    ((Function.Embedding.subtype _).trans (Fintype.equivFin (Edge b m t)).toEmbedding)
  first := by
    intro e
    obtain ⟨⟨a,ha⟩,rfl⟩ := (codes S.edges).surjective e
    change Fintype.equivFin _ (value S.vertices ((rows S).first.get (idOf _ a ha))) =
      (graph G s).first.get (Fintype.equivFin _ (value S.edges (idOf _ a ha)))
    simp only [first_row,value,idOf,Equiv.symm_apply_apply,first_edge]
  second := by
    intro e
    obtain ⟨⟨a,ha⟩,rfl⟩ := (codes S.edges).surjective e
    change Fintype.equivFin _ (value S.vertices ((rows S).second.get (idOf _ a ha))) =
      (graph G s).second.get (Fintype.equivFin _ (value S.edges (idOf _ a ha)))
    simp only [second_row,value,idOf,Equiv.symm_apply_apply,second_edge]

theorem ordinary_lower (h : Contains M S) (ht : 2 ≤ t) (k) (ok : ordinaryColorable (rows S) k) :
    t+1 ≤ k := by
  obtain ⟨w,ok⟩ := ok
  let P := fun _ : Fin b => range k
  let Q := fun _ : Fin m => range k
  obtain ⟨z⟩ := read_from S (fun v => P v.1) (CGMNChainPropagation.edgeList P Q)
    (fun x hx => palette_get _ _) (fun e he => by cases e <;> exact palette_get _ _) ok
  exact CGMNOrdinaryBlocks.private_star_lower ht
    (CGMNSubgraphObstruction.block h z (M.branch 0) (branch_on M 0))

theorem subgraph_gap (h : Contains M S) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) :
    IsLeast {k | ordinaryColorable (rows S) k} (t+1) ∧
    IsLeast {k | totalChoosable (rows S) k} (t+2) := by
  have hb : 0 < b := (M.branch 0).isLt.trans_le' (Nat.zero_le _)
  obtain ⟨V,E,hv,he,bad⟩ := CGMNSubgraphObstruction.bad_lists h ht lift
  refine ⟨⟨ordinary_mono (inclusion S) (proposition_3 G s hb ht).1,
      fun k ok => ordinary_lower h (by omega) k ok⟩,
    choose_mono (inclusion S) (proposition_7 G s ht),?_⟩
  intro k colorable
  by_contra! small
  exact bad (colorable V E (fun v => (hv v).ge.trans' (by omega)) (fun e => (he e).ge.trans' (by omega)))

theorem support_gap (G : Multi b m) (s : Numbering G t) (M : Model H) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) :
    IsLeast {k | ordinaryColorable (rows (core G s M)) k} (t+1) ∧
    IsLeast {k | totalChoosable (rows (core G s M)) k} (t+2) :=
  subgraph_gap (core_contains G s M) ht lift

end MathPapers.Combinatorics.CGMNSubgraphGap
