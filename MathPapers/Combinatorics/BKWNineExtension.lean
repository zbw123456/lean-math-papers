import MathPapers.Combinatorics.BKWNineBlocks
import MathPapers.Combinatorics.BKWSevenAlgorithm

/-! Transfer the structural witness to the input numbering, then count the
colours excluded at its high end before invoking the bipartite solver. -/
namespace MathPapers.Combinatorics.BKWNineExtension
open Finset BKWCut BKWNineRestriction BKWNineBlocks BKWSevenPaint BKWSevenState
open BKWSevenBatch BKWSevenPeel BKWSevenBlock BKWBipartitePart BKWVertexGraph
variable {n m : ℕ} {C : Type*} [DecidableEq C]

theorem lift_block (G : Multi n m) (A : Finset (Fin m)) {B U D} (h : block (compact G A) univ B U D) :
    block G A (B.map (embed A)) (U.map (embed (support G A))) D := by
  refine ⟨h.1.map,?_,?_⟩
  · intro f hf; obtain ⟨e,_,rfl⟩ := mem_map.mp hf; exact member A e
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    obtain ⟨x,w,a,xu,wu,small,full,slack⟩ := h.2.2 e he
    refine ⟨embed _ x,embed _ w,?_,mem_map.mpr ⟨x,xu,rfl⟩,by simpa using wu,?_,?_,?_⟩
    · rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ends]
    · rw [←compact_degree]; exact small
    · rw [mapped_degree,←compact_degree]; exact full
    · rw [mapped_degree,mapped_degree,←compact_degree]; exact slack

def smallVertex (G : Multi n m) (S : Active n m) := (List.finRange n).find? fun x =>
  decide (Sum.inl x∈S ∧ degree G (edges S) x≤6)

theorem vertex_gone {G : Multi n m} {S : Active n m} (none : smallVertex G S=Option.none)
    {x} (sm : degree G (edges S) x≤6) : Sum.inl x∉S := fun mem =>
  List.find?_eq_none.mp none x (List.mem_finRange x) (decide_eq_true ⟨mem,sm⟩)

theorem small_safe {G : Multi n m} {S : Active n m} {L : Item n m → List C} {D eps}
    (pres : held G S) (md : mode S eps) (big : 12≤D)
    (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card)
    {x} (hit : smallVertex G S=some x) : safe G L S (.inl x) := by
  obtain ⟨mem,sm⟩ := of_decide_eq_true (List.find?_some (p := fun v => decide (Sum.inl v∈S ∧ degree G (edges S) v≤6)) hit)
  have := md x mem
  have := supply (.inl x) (md x mem)
  have := vertex_neighbors G S pres mem
  exact ⟨mem,by omega,held_vertex G S pres x⟩

theorem single_edge {G : Multi n m} {S : Active n m} {L : Item n m → List C} {D eps}
    (pres : held G S) (md : mode S eps) (none : smallVertex G S=Option.none)
    (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card)
    {e x w} (he : e∈edges S) (a : ends G e x w) (sm : degree G (edges S) x≤6)
    (pair : degree G (edges S) x + degree G (edges S) w ≤ D+1) : safe G L S (.inr e) := by
  have row := (mem_filter.mp he).2
  have gone := vertex_gone none sm
  have inc : incident G x e := a.imp And.left And.left
  have count : (verticesOn S (G.first.get e) (G.second.get e)).card ≤ eps := by
    by_cases zero : eps=0
    · have eq : verticesOn S (G.first.get e) (G.second.get e)=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro t ht
        obtain ⟨mem,ts⟩ := mem_inter.mp ht
        simp only [mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl <;> have := md _ ts <;> omega
      simp [eq]
    · exact (other_one S inc gone).trans (by omega)
  have adj := edge_neighbors G S row
  have budget := supply (.inr e) trivial
  exact ⟨row,by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega,held_edge G S pres inc gone⟩

theorem block_extension {G : Multi n m} {S : Active n m} {L : Item n m → List C} {eps D B U}
    (h : block G (edges S) B U D) (pres : held G S) (md : mode S eps)
    (none : smallVertex G S=Option.none) (cap : BKWShannon.maxDegree G≤D)
    (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card) :
    tags B ⊆ S ∧ held G (S \ tags B) ∧ separated G (mark B) (sideOf U) ∧ enough G L S B := by
  have side {e} (he : e∈B) := h.2.2 e he
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht; obtain ⟨e,he,rfl⟩ := mem_image.mp ht; exact (mem_filter.mp (h.2.1 he)).2
  · intro e l r
    refine mem_sdiff.mpr ⟨pres e (mem_sdiff.mp l).1 (mem_sdiff.mp r).1,fun eb => ?_⟩
    obtain ⟨x,w,a,_,_,sm,_,_⟩ := side ((mem_tags B e).mp eb)
    have gone := vertex_gone none (by omega : degree G (edges S) x≤6)
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact gone (mem_sdiff.mp l).1
    · exact gone (mem_sdiff.mp r).1
  · intro e he
    obtain ⟨x,w,a,xu,wu,_⟩ := side ((marked ..).mp he)
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [BKWSevenBlock.side_get,xu,wu]
  · intro e he
    obtain ⟨x,w,a,_,_,sm,full,slack⟩ := side he
    have eq : incidentRows G B x=incidentRows G (edges S) x :=
      eq_of_subset_of_card_le (filter_subset_filter _ h.2.1) full.ge
    have all : incidentRows G (edges S) x⊆B := by rw [←eq]; exact filter_subset ..
    have lost := residual_count G S B md a (vertex_gone none (by omega : degree G (edges S) x≤6)) all h.2.1
    have hi := (degree_le G (edges S) w).trans cap
    have budget := supply (.inr e) trivial
    have bound : max (degree G B x) (degree G B w)+(neighbors G (S \ tags B) (.inr e)).card ≤ (L (.inr e)).toFinset.card := by omega
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bound
    · simpa only [max_comm] using bound

end MathPapers.Combinatorics.BKWNineExtension
