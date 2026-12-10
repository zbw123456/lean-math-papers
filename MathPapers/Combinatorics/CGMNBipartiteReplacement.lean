import MathPapers.Combinatorics.CGMNReplacement

/-! CGMN, arXiv:2611.37707v1, remark following Theorem 2, pp. 2–3.
We give both directions for every incidence numbering. The reverse
direction uses one private vertex in each block. -/
namespace MathPapers.Combinatorics.CGMNBipartiteReplacement

open Finset BKWCut BKWVertexGraph CGMNReplacement
variable {b m t : ℕ}

theorem endpoint_iff (G : Multi b m) (χ : Fin b → Bool) :
    twoColor G univ χ ↔ ∀ e, χ (G.first.get e) ≠ χ (G.second.get e) := by
  constructor
  · intro proper e
    exact proper _ (mem_univ _) _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  · rintro h x _ y _ ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact h e
    · exact (h e).symm

def liftSide (χ : Fin b → Bool) (x : Vertex b t) : Bool :=
  x.2.elim (fun _ => !(χ x.1)) (fun _ => χ x.1)

theorem lift_bipartite (G : Multi b m) (s : Numbering G t) (χ : Fin b → Bool)
    (proper : twoColor G univ χ) :
    twoColor (graph G s) univ (fun v => liftSide χ ((Fintype.equivFin _).symm v)) := by
  apply (endpoint_iff ..).2
  intro k
  obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective k
  simp only [first_edge,second_edge,Equiv.symm_apply_apply]
  cases e with
  | inl a => rcases a with ⟨x,i,j⟩; simp [start,stop,liftSide]
  | inr e => exact (endpoint_iff G χ).1 proper e

theorem terminals_equal (G : Multi b m) (s : Numbering G t) (ht : 2 ≤ t)
    (χ : Fin (Fintype.card (Vertex b t)) → Bool) (proper : twoColor (graph G s) univ χ)
    (x : Fin b) (j k : Fin t) :
    χ (Fintype.equivFin _ (term (x,j))) = χ (Fintype.equivFin _ (term (x,k))) := by
  let i : Fin (t-1) := ⟨0,by omega⟩
  have ne (l : Fin t) : χ (Fintype.equivFin _ (priv x i)) ≠ χ (Fintype.equivFin _ (term (x,l))) := by
    have := (endpoint_iff _ _).1 proper (Fintype.equivFin _ (.inl (x,i,l) : Edge b m t))
    simpa only [first_edge,second_edge,start,stop] using this
  exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ (ne j) (ne k)

theorem descend_bipartite (G : Multi b m) (s : Numbering G t) (ht : 2 ≤ t)
    (χ : Fin (Fintype.card (Vertex b t)) → Bool) (proper : twoColor (graph G s) univ χ) :
    twoColor G univ (fun x => χ (Fintype.equivFin _ (term (x,(⟨0,by omega⟩ : Fin t))))) := by
  apply (endpoint_iff ..).2
  intro e
  have h := (endpoint_iff _ _).1 proper (Fintype.equivFin _ (.inr e : Edge b m t))
  simp only [first_edge,second_edge,start,stop] at h
  rw [terminals_equal G s ht χ proper (G.first.get e) _ (firstPort G s e).2,
    terminals_equal G s ht χ proper (G.second.get e) _ (secondPort G s e).2]
  exact h

theorem bipartite_iff (G : Multi b m) (s : Numbering G t) (ht : 2 ≤ t) :
    (∃ χ, twoColor (graph G s) univ χ) ↔ ∃ χ, twoColor G univ χ :=
  ⟨fun ⟨χ,h⟩ => ⟨_,descend_bipartite G s ht χ h⟩,fun ⟨χ,h⟩ => ⟨_,lift_bipartite G s χ h⟩⟩

/-- At degree zero there are no connectors. At degree one the sole terminal
is already a representative of its block. -/
theorem bipartite_iff_all (G : Multi b m) (s : Numbering G t) :
    (∃ χ, twoColor (graph G s) univ χ) ↔ ∃ χ, twoColor G univ χ := by
  cases t with
  | zero =>
    have bp : twoColor G univ (fun _ => false) := (endpoint_iff ..).2
      (fun e => Fin.elim0 (firstPort G s e).2)
    exact ⟨fun _ => ⟨_,bp⟩,fun _ => ⟨_,lift_bipartite G s _ bp⟩⟩
  | succ t =>
    cases t with
    | zero =>
      refine ⟨?_,fun ⟨χ,h⟩ => ⟨_,lift_bipartite G s χ h⟩⟩
      rintro ⟨χ,h⟩
      refine ⟨fun x => χ (Fintype.equivFin _ (term (x,(0 : Fin 1)))),(endpoint_iff ..).2 ?_⟩
      intro e
      have ne := (endpoint_iff _ _).1 h (Fintype.equivFin _ (.inr e : Edge b m 1))
      have one (j : Fin (0+1)) : j = 0 := Fin.ext (by omega)
      simpa only [first_edge,second_edge,start,stop,term,one (firstPort G s e).2,
        one (secondPort G s e).2] using ne
    | succ t => exact bipartite_iff G s (by omega)

end MathPapers.Combinatorics.CGMNBipartiteReplacement
