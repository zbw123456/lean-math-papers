import MathPapers.Combinatorics.CGMNBlockTransfer

/-! Size and degree of the replacement graph, including parallel base edges. -/
namespace MathPapers.Combinatorics.CGMNReplacementDegrees

open Finset BKWCut CGMNReplacement CGMNBlockTransfer
variable {b m t : ℕ} (G : Multi b m) (s : Numbering G t)

theorem vertex_count (b t : ℕ) : Fintype.card (Vertex b t) = (2*t-1)*b := by
  simp only [Vertex,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  rw [Nat.mul_comm]
  congr 1
  omega

theorem edge_count (b m t : ℕ) : Fintype.card (Edge b m t) = b*((t-1)*t)+m := by
  simp [Edge]

noncomputable def localStar (x : Vertex b t) : Finset (Edge b m t) := by
  classical exact univ.filter (atVertex G s x)

theorem star_card (x : Vertex b t) :
    (star (graph G s) (Fintype.equivFin _ x)).card = (localStar G s x).card := by
  classical
  have eq : star (graph G s) (Fintype.equivFin _ x) =
      (localStar G s x).map (Fintype.equivFin _).toEmbedding := by
    ext k
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective k
    simp [BKWCut.star,BKWCut.incident,first_edge,second_edge,localStar,atVertex,eq_comm]
  rw [eq,card_map]

theorem private_star (x : Fin b) (i : Fin (t-1)) :
    localStar G s (priv x i) = univ.image (fun j : Fin t => (Sum.inl (x,i,j) : Edge b m t)) := by
  classical
  ext e
  simp [localStar,private_incidence,eq_comm]

theorem terminal_star (p : Port b t) :
    localStar G s (term p) = insert (.inr (portEdge G s p))
      (univ.image (fun i : Fin (t-1) => (Sum.inl (p.1,i,p.2) : Edge b m t))) := by
  classical
  ext e
  simp [localStar,terminal_incidence,eq_comm,or_comm]

theorem replacement_regular (ht : 0 < t) (v) : (star (graph G s) v).card = t := by
  classical
  obtain ⟨⟨x,i | j⟩,rfl⟩ := (Fintype.equivFin (Vertex b t)).surjective v
  · rw [star_card,show (x,Sum.inl i) = priv x i from rfl,private_star]
    rw [card_image_of_injective]
    · simp
    · exact fun _ _ h => congrArg (fun p => p.2.2) (Sum.inl.inj h)
  · rw [star_card,show (x,Sum.inr j) = term (x,j) from rfl,terminal_star,card_insert_of_not_mem (by simp)]
    rw [card_image_of_injective]
    · simp; omega
    · exact fun _ _ h => congrArg (fun p => p.2.1) (Sum.inl.inj h)

end MathPapers.Combinatorics.CGMNReplacementDegrees
