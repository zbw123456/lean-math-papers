import MathPapers.Combinatorics.BKWEightReach
import MathPapers.Combinatorics.BKWEightConfigurations

/-! Detect a cycle by deleting one unordered edge and testing reachability.
Then remove redundant input rows until the returned mask is a single cycle. -/
namespace MathPapers.Combinatorics.BKWEightCycles
open Finset BKWCut BKWSevenCycles BKWEightReach
variable {n m : ℕ}

def broken (G : Multi n m) (A : Finset (Fin m)) (e : Fin m) :=
  graph G A \ SimpleGraph.fromEdgeSet {key G e}

instance (G : Multi n m) (A : Finset (Fin m)) (e) : DecidableRel (broken G A e).Adj :=
  fun x y => inferInstanceAs (Decidable ((s(x,y) ∈ A.image (key G) ∧ x≠y) ∧ ¬(s(x,y)=key G e ∧ x≠y)))

def loopAt (G : Multi n m) (A : Finset (Fin m)) (e : Fin m) :=
  decide (e∈A ∧ G.second.get e ∈ fill (broken G A e) n {G.first.get e})

def test (G : Multi n m) (A : Finset (Fin m)) := (List.finRange m).any (loopAt G A)

def cyclic (G : Multi n m) (A : Finset (Fin m)) :=
  ∃ (x : Fin n) (p : (graph G A).Walk x x), p.IsCycle

theorem test_spec (G : Multi n m) (A : Finset (Fin m)) : test G A=true ↔ cyclic G A := by
  simp only [test,List.any_eq_true,List.mem_finRange,true_and,loopAt,decide_eq_true_eq,reach_iff]
  constructor
  · rintro ⟨e,he,path⟩
    obtain ⟨x,p,cy,_⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨row_adj G he,path⟩
    exact ⟨x,p,cy⟩
  · rintro ⟨x,p,cy⟩
    have ne : p.edges ≠ [] := by
      intro h; have len := p.length_edges; have bound := cy.three_le_length; rw [h] at len; simp at len; omega
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil p.edges ne
    have member := p.edges_subset_edgeSet hk
    rw [graph,SimpleGraph.edgeSet_fromEdgeSet] at member
    obtain ⟨e,he,rfl⟩ := mem_image.mp member.1
    exact ⟨e,he,(SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨x,p,cy,hk⟩).2⟩

theorem cyclic_mono (G : Multi n m) {A B : Finset (Fin m)} (sub : A⊆B) : cyclic G A → cyclic G B := by
  rintro ⟨x,p,cy⟩
  have inc : graph G A≤graph G B := SimpleGraph.fromEdgeSet_mono (image_subset_image sub)
  exact ⟨x,p.mapLe inc,cy.mapLe inc⟩

def shrink (G : Multi n m) : List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [],A => A
  | e::xs,A => shrink G xs (if test G (A.erase e) then A.erase e else A)

theorem shrink_spec (G : Multi n m) (xs : List (Fin m)) (A : Finset (Fin m)) :
    shrink G xs A ⊆ A ∧ (cyclic G A → cyclic G (shrink G xs A)) ∧
    ∀ e∈xs, e∈shrink G xs A → ¬cyclic G ((shrink G xs A).erase e) := by
  induction xs generalizing A with
  | nil => simp [shrink]
  | cons e xs ih =>
    by_cases ok : test G (A.erase e)=true
    · simp only [shrink,ok,if_true]
      obtain ⟨sub,keep,minimal⟩ := ih (A.erase e)
      refine ⟨sub.trans (erase_subset ..),fun _ => keep ((test_spec ..).mp ok),?_⟩
      intro f hf h
      rcases List.mem_cons.mp hf with rfl|later
      · exact False.elim ((mem_erase.mp (sub h)).1 rfl)
      · exact minimal f later h
    · simp only [shrink,ok,if_false]
      obtain ⟨sub,keep,minimal⟩ := ih A
      refine ⟨sub,keep,?_⟩
      intro f hf h
      rcases List.mem_cons.mp hf with rfl|later
      · exact fun cy => ok ((test_spec ..).mpr (cyclic_mono G (erase_subset_erase _ sub) cy))
      · exact minimal f later h

def exactCycle (G : Multi n m) (A : Finset (Fin m)) :=
  ∃ (x : Fin n) (p : (graph G A).Walk x x), p.IsCycle ∧ p.edges.toFinset = A.image (key G)

theorem exact_of_minimal {G : Multi n m} {A : Finset (Fin m)} (cy : cyclic G A)
    (minimal : ∀ e∈A, ¬cyclic G (A.erase e)) : exactCycle G A := by
  obtain ⟨x,p,hp⟩ := cy
  refine ⟨x,p,hp,?_⟩
  ext k
  constructor
  · intro hk
    have h := p.edges_subset_edgeSet (List.mem_toFinset.mp hk)
    rw [graph,SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  · intro hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    by_contra no
    apply minimal e he
    have incl : ∀ z ∈ p.edges, z ∈ (graph G (A.erase e)).edgeSet := by
      intro z hz
      have old := p.edges_subset_edgeSet hz
      rw [graph,SimpleGraph.edgeSet_fromEdgeSet] at old ⊢
      obtain ⟨f,hf,eq⟩ := mem_image.mp old.1
      refine ⟨mem_image.mpr ⟨f,mem_erase.mpr ⟨?_,hf⟩,eq⟩,old.2⟩
      rintro rfl
      exact no (List.mem_toFinset.mpr (eq ▸ hz))
    exact ⟨x,p.transfer _ incl,hp.transfer incl⟩

end MathPapers.Combinatorics.BKWEightCycles
