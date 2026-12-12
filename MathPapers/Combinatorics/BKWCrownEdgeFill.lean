import MathPapers.Combinatorics.BKWCrownEdgeRows

/-! Drop the colour of the chosen endpoint before restoring a missing row. -/
namespace MathPapers.Combinatorics.BKWCrownEdgeFill
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWCoreTransfer BKWCoreInduced BKWVariableLists BKWTotalColoring BKWRectangleSubgraphs
  BKWSevenChoice BKWCrownEdgeRows
variable {n m k : ℕ} {C : Type*} [DecidableEq C]

def without (G : Multi n m) (e : Fin m) := select G (univ.erase e)

theorem restore (G : Multi n m) (L : Item n m → List C) (S : Active n m) {i}
    (mem : i ∈ S) (slack : (neighbors G S i).card < (L i).toFinset.card)
    (ok : ∃ w, valid G L (S.erase i) w) : ∃ w, valid G L S w := by
  obtain ⟨w,good⟩ := ok
  have sub : neighbors G (S.erase i) i ⊆ neighbors G S i :=
    filter_subset_filter _ (erase_subset ..)
  have ex := extend G L (S.erase i) i w good (not_mem_erase _ _)
    (lt_of_le_of_lt (card_le_card sub) slack)
  rw [insert_erase mem] at ex
  exact ⟨_,ex⟩

theorem light (G : Multi n m) {e : Fin m} {x} (hit : incident G x e)
    (small : 2*(BKWCut.star G x).card < k)
    (pair : (BKWCut.star G (G.first.get e)).card + (BKWCut.star G (G.second.get e)).card ≤ k)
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
  have us : edges U = univ := by simp [edges,U]
  have ss : edges S = univ := by simp [edges,S,U]
  have available : totalChoosable (select G (edges A)) k := by
    have eq : edges A = univ.erase e := by ext f; simp [A,S,U,edges]
    rw [eq]
    exact ok
  obtain ⟨⟨v,c⟩,good⟩ := available V (takeInput (edges A) E) hv
    (by simpa using fun i => he (embed (edges A) i))
  have start : ∃ w, valid G L A w := ⟨_,back G A ha V E v c good⟩
  have edge : (neighbors G S (.inr e)).card < (L (.inr e)).toFinset.card := by
    have bound := edge_neighbors G S ee
    rw [ss] at bound
    have one := other_one S hit hx
    change (neighbors G S (.inr e)).card < (E.get e).toFinset.card
    change degree G univ _ + degree G univ _ ≤ k at pair
    have := he e
    omega
  have vertex : (neighbors G U (.inl x)).card < (L (.inl x)).toFinset.card := by
    have bound := vertex_neighbors G U hu (x := x) (mem_univ _)
    rw [us] at bound
    exact lt_of_le_of_lt bound (lt_of_lt_of_le small (hv x))
  obtain ⟨w,done⟩ := restore G L U (mem_univ _) vertex (restore G L S ee edge start)
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w done
  exact ⟨(a,b),legal⟩

end MathPapers.Combinatorics.BKWCrownEdgeFill
