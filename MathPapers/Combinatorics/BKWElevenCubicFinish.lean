import MathPapers.Combinatorics.BKWTenFivePeel
import MathPapers.Combinatorics.BKWShorePrecolor

/-! Combine two disjoint partial total colourings, then fill objects
whose entire neighbourhood is smaller than the corresponding list. -/
namespace MathPapers.Combinatorics.BKWElevenCubicFinish
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWCoreSets BKWCoreInduced BKWSevenState
variable {n m : ℕ}

theorem merge (G : Multi n m) (L : Item n m → List ℕ) (A B : Active n m)
    (w t : Table n m ℕ) (dis : Disjoint A B) (old : valid G L A w)
    (new : valid G (free G L A w) B t) : ∃ f, valid G L (A∪B) f := by
  let f := table (fun i => if i∈A then entry w i else entry t i)
  have left (i) (hi : i∈A) : entry f i=entry w i := by simp [f,lookup,hi]
  have right (i) (hi : i∈B) : entry f i=entry t i := by
    have out : i∉A := fun h => disjoint_left.mp dis h hi
    simp [f,lookup,out]
  have both (i) (hi : i∈B) (j) (hj : j∈A) (rel : conflict G i j) : entry f i≠entry f j := by
    obtain ⟨c,hc,eq⟩ := new.1 i hi
    rw [right i hi,left j hj,eq]
    intro same
    exact (of_decide_eq_true (List.mem_filter.mp hc).2)
      (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,rel⟩,by simp [←same]⟩)
  refine ⟨f,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with a|b
    · rw [left i a]
      exact old.1 i a
    · obtain ⟨c,hc,eq⟩ := new.1 i b
      exact ⟨c,(List.mem_filter.mp hc).1,(right i b).trans eq⟩
  · intro i hi j hj rel
    rcases mem_union.mp hi with a|b <;> rcases mem_union.mp hj with c|d
    · rw [left i a,left j c]; exact old.2 i a j c rel
    · exact (both j d i a (flip_conflict G rel)).symm
    · exact both i b j c rel
    · rw [right i b,right j d]; exact new.2 i b j d rel

theorem finish (G : Multi n m) (L : Item n m → List ℕ) (A : Active n m) (w)
    (old : valid G L A w) (room : ∀ i, i∉A → (neighbors G univ i).card < (L i).toFinset.card) :
    ∃ t, valid G L univ t := by
  have more (B : Active n m) : ∃ f, valid G L (A∪B) f := by
    induction B using Finset.induction_on with
    | empty => exact ⟨w,by simpa using old⟩
    | @insert x B out ih =>
      obtain ⟨u,ok⟩ := ih
      rw [union_insert]
      by_cases inside : x∈A
      · rw [insert_eq_of_mem (mem_union_left B inside)]
        exact ⟨u,ok⟩
      have sub : neighbors G (A∪B) x ⊆ neighbors G univ x :=
        fun y h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      exact ⟨_,BKWSevenPaint.extend G L _ x u ok (by simp [inside,out])
        ((card_le_card sub).trans_lt (room x inside))⟩
  simpa only [union_eq_right.mpr (subset_univ A)] using more univ

theorem fill_vertices (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (A : Active n m) (w) (old : valid G (lists V E) A w)
    (edges : ∀ e, Sum.inr e∈A)
    (slack : ∀ x, Sum.inl x∉A → 2*(star G x).card<(V.get x).toFinset.card) :
    ∃ z, totalLegal G V E z := by
  have room (i) (out : i∉A) : (neighbors G univ i).card < (lists V E i).toFinset.card := by
    rcases i with x|e
    · have h := vertex_neighbors G univ (fun e _ _ => mem_univ _) (mem_univ (Sum.inl x : Item n m))
      exact h.trans_lt (by simpa [lists,degree,incidentRows,BKWSevenState.edges,BKWCut.star] using slack x out)
    · exact (out (edges e)).elim
  obtain ⟨t,ok⟩ := finish G _ A w old room
  obtain ⟨v,e,_,_,legal⟩ := BKWTheoremSeven.total_result G V E t (by simpa [BKWTheoremSeven.start] using ok)
  exact ⟨(v,e),legal⟩

end MathPapers.Combinatorics.BKWElevenCubicFinish
