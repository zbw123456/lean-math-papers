import MathPapers.Combinatorics.BKWCrownMultiCounts

/-! Sharpen the BKWCrownEdgeFill.light argument by counting distinct
neighbours and the overlap of parallel rows. -/
namespace MathPapers.Combinatorics.BKWCrownMultiFill
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWCoreInduced BKWVariableLists BKWTotalColoring BKWSevenChoice BKWCrownEdgeRows
  BKWCrownEdgeFill BKWCrownMultiCounts BKWCrownEdge CGMNColorGap
variable {n m k : ℕ} {strict : Bool}

theorem fill_precise (G : Multi n m) {e : Fin m} {x} (hit : incident G x e)
    (small : sdeg G x + d G x < k)
    (pair : d G (G.first.get e) + d G (G.second.get e) < k + mult G (G.first.get e) (G.second.get e))
    (ok : totalChoosable (without G e) k) : totalChoosable G k := by
  intro V E hv he
  let L := lists V E
  let U : Active n m := univ
  let S := U.erase (Sum.inl x)
  let A := S.erase (Sum.inr e)
  have hu : held G U := fun _ _ _ => mem_univ _
  have hx : Sum.inl x ∉ S := not_mem_erase _ _
  have hs : held G S := held_vertex G U hu x
  have ha : held G A := held_edge G S hs hit hx
  have ee : Sum.inr e ∈ S := by simp [S,U]
  have available : totalChoosable (select G (edges A)) k := by
    have eq : edges A = univ.erase e := by ext f; simp [A,S,U,edges]
    rw [eq]
    exact ok
  obtain ⟨⟨v,c⟩,good⟩ := available V (takeInput (edges A) E) hv
    (by simpa using fun i => he (embed (edges A) i))
  have start : ∃ w, valid G L A w := ⟨_,back G A ha V E v c good⟩
  have edge : (neighbors G S (.inr e)).card < (L (.inr e)).toFinset.card := by
    have bound := edge_count G e hit
    change (neighbors G (univ.erase (.inl x)) (.inr e)).card < (E.get e).toFinset.card
    have := he e
    omega
  have vertex : (neighbors G U (.inl x)).card < (L (.inl x)).toFinset.card :=
    lt_of_eq_of_lt (vertex_count G x) (lt_of_lt_of_le small (hv x))
  obtain ⟨w,done⟩ := restore G L U (mem_univ _) vertex (restore G L S ee edge start)
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w done
  exact ⟨(a,b),legal⟩

theorem forced (G : Multi n m) (ok : Critical strict G) (e : Fin m) {x}
    (hit : incident G x e) (low : d G (G.first.get e) + d G (G.second.get e) ≤
      totalNumber G + mult G (G.first.get e) (G.second.get e)) :
    totalNumber G + 1 ≤ sdeg G x + d G x := by
  by_contra! small
  have le : totalListNumber G ≤ totalNumber G + 1 :=
    (BKWCrownNumbers.list_min G).2 (fill_precise G hit small (by omega) (row_lists G ok e))
  have := ok.1.1.2
  omega

end MathPapers.Combinatorics.BKWCrownMultiFill
