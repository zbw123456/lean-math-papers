import MathPapers.Combinatorics.CGMNSubgraphDegrees
import MathPapers.Combinatorics.CGMNCompleteBase

/-! A nonregular example for each t ≥ 3. Use the fixed six-vertex
subdivision in K_{t,t}. Its two internal vertices occur on different
paths. The connector between them is absent from F_T, giving a terminal
of degree t−1 while every private vertex has degree t. -/
namespace MathPapers.Combinatorics.CGMNNonregularExamples

open Finset BKWCut CGMNReplacement CGMNPartialTrace CGMNSubdivision CGMNSubgraphRows
open CGMNSubdivisionSupport CGMNSubgraphDegrees CGMNSubgraphObstruction CGMNCompleteBase
open CGMNReplacementBounds BKWSevenChoice
abbrev M (t : ℕ) (ht : 3 ≤ t) := complete_model t ht
noncomputable abbrev S (t : ℕ) (ht : 3 ≤ t) := core (base t) (numbering t) (M t ht)

theorem mapped_nodes (t : ℕ) (ht : 3 ≤ t) (p : Pair) :
    nodes (M t ht) p = (nodes six_vertex_model p).map (includeVertex t ht) := by
  simp [nodes,M,complete_model,six_vertex_model]

local instance : BEq (Fin 3 ⊕ Fin 3) := instBEqOfDecidableEq

theorem internal_pair_absent (p : Pair) :
    ¬((Sum.inl (2 : Fin 3)) ∈ nodes six_vertex_model p ∧ (Sum.inr (2 : Fin 3)) ∈ nodes six_vertex_model p) :=
  (by decide : ∀ p : Pair, ¬((Sum.inl (2 : Fin 3)) ∈ nodes six_vertex_model p ∧
    (Sum.inr (2 : Fin 3)) ∈ nodes six_vertex_model p)) p

def unused (t : ℕ) (ht : 3 ≤ t) := BKWCompleteBipartite.edge (Fin.castLE ht (2 : Fin 3)) (Fin.castLE ht (2 : Fin 3))

theorem absent (t : ℕ) (ht : 3 ≤ t) : (Sum.inr (unused t ht) : Edge (t+t) (t*t) t) ∉ (S t ht).edges := by
  intro inc
  obtain ⟨p,hp⟩ := ((core_edge (M t ht) _).mp inc).1
  obtain ⟨left,right⟩ := mem_steps_endpoints _ _ _ (List.mem_toFinset.mp hp)
  have old (u : Fin 3 ⊕ Fin 3) (h : includeVertex t ht u ∈ nodes (M t ht) p) :
      u ∈ nodes six_vertex_model p := by
    rw [mapped_nodes] at h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    exact (includeVertex t ht).injective eq ▸ hv
  apply internal_pair_absent p
  apply And.intro (old (.inl 2) ?_) (old (.inr 2) ?_)
  · change BKWCompleteBipartite.left t (Fin.castLE ht (2 : Fin 3)) ∈ _
    simpa only [base,unused,BKWCompleteBipartite.first_edge] using left
  · change BKWCompleteBipartite.right t (Fin.castLE ht (2 : Fin 3)) ∈ _
    simpa only [base,unused,BKWCompleteBipartite.second_edge] using right

theorem internal_present (t : ℕ) (ht : 3 ≤ t) :
    OnModel (M t ht) (firstPort (base t) (numbering t) (unused t ht)).1 := by
  let p : Pair := ⟨(2,3),by decide⟩
  have inside : (Sum.inl (2 : Fin 3)) ∈ nodes six_vertex_model p := by decide
  refine ⟨p,?_⟩
  change (base t).first.get (unused t ht) ∈ _
  rw [mapped_nodes]
  have eq : (base t).first.get (unused t ht) = includeVertex t ht (.inl 2) :=
    BKWCompleteBipartite.first_edge _ _
  rw [eq]
  exact List.mem_map_of_mem inside

theorem unequal_degrees (t : ℕ) (ht : 3 ≤ t) :
    ∃ x y, (star (rows (S t ht)) x).card = t ∧ (star (rows (S t ht)) y).card = t-1 := by
  let p := firstPort (base t) (numbering t) (unused t ht)
  let i : Fin (t-1) := ⟨0,by omega⟩
  have h := core_contains (base t) (numbering t) (M t ht)
  exact ⟨_,_,private_degree h (branch_on (M t ht) 0) i,
    missing_connector_degree h p (internal_present t ht) (by simpa only [p,port_first] using absent t ht)⟩

theorem nonregular_gap (t : ℕ) (ht : 3 ≤ t) :
    (¬∃ d, ∀ v, (star (rows (S t ht)) v).card = d) ∧
    (∀ v, 0 < (star (rows (S t ht)) v).card) ∧ BKWShannon.maxDegree (rows (S t ht)) = t ∧
    IsLeast {k | ordinaryColorable (rows (S t ht)) k} (t+1) ∧
    IsLeast {k | totalChoosable (rows (S t ht)) k} (t+2) := by
  refine ⟨?_,core_no_isolates _ _ _ (by omega),maximum_degree (core_contains ..) (by omega),
    CGMNSubgraphGap.support_gap _ _ _ ht id⟩
  rintro ⟨d,h⟩
  obtain ⟨x,y,hx,hy⟩ := unequal_degrees t ht
  have eq := (h x).trans (h y).symm
  omega

end MathPapers.Combinatorics.CGMNNonregularExamples
