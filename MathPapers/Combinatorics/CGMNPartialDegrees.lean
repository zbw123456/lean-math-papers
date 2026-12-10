import MathPapers.Combinatorics.CGMNPartialReplacement

/-! Regularity is preserved when only selected vertices are replaced.
The stars at an unreplaced vertex are exactly its original edge rows. -/
namespace MathPapers.Combinatorics.CGMNPartialDegrees

open Finset BKWCut CGMNPartialReplacement
variable {b m t : ℕ} (R : Finset (Fin b))

theorem vertex_count (t : ℕ) :
    Fintype.card (Vertex R t) = R.card * (t-1+t) + (b-R.card) := by
  simp [Vertex,card_compl]

theorem edge_count (m t : ℕ) :
    Fintype.card (Edge R m t) = R.card * ((t-1)*t) + m := by
  simp [Edge]

theorem attach_ne_priv (p : CGMNReplacement.Port b t) (x : ↥R) (i : Fin (t-1)) :
    CGMNPartialReplacement.attach R p ≠ priv x i := by
  unfold CGMNPartialReplacement.attach
  split <;> simp [priv,term]

theorem attach_eq_term (p : CGMNReplacement.Port b t) (x : ↥R) (j : Fin t) :
    CGMNPartialReplacement.attach R p = term x j ↔ p = (x.val,j) := by
  obtain ⟨y,k⟩ := p
  rcases x with ⟨x,hx⟩
  by_cases hy : y ∈ R
  · simp [CGMNPartialReplacement.attach,hy,term,Subtype.ext_iff]
  · have ne : y ≠ x := fun eq => hy (eq ▸ hx)
    simp [CGMNPartialReplacement.attach,hy,term,ne]

theorem attach_eq_unreplaced (p : CGMNReplacement.Port b t) (x : ↥(Rᶜ)) :
    CGMNPartialReplacement.attach R p = .inr x ↔ p.1 = x.val := by
  obtain ⟨y,k⟩ := p
  rcases x with ⟨x,hx⟩
  by_cases hy : y ∈ R
  · have ne : y ≠ x := fun eq => (mem_compl.mp hx) (eq ▸ hy)
    simp [CGMNPartialReplacement.attach,hy,term,ne]
  · simp [CGMNPartialReplacement.attach,hy,Subtype.ext_iff]

variable (G : Multi b m) (s : CGMNReplacement.Numbering G t)

noncomputable def localStar (v : Vertex R t) : Finset (Edge R m t) := by
  classical exact univ.filter (atVertex G s R v)

theorem star_card (v : Vertex R t) :
    (star (graph G s R) (Fintype.equivFin _ v)).card = (localStar R G s v).card := by
  classical
  have eq : star (graph G s R) (Fintype.equivFin _ v) = (localStar R G s v).map (Fintype.equivFin _).toEmbedding := by
    ext k
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective k
    simp [BKWCut.star,incident,first_edge,second_edge,localStar,atVertex,eq_comm]
  rw [eq,card_map]

theorem private_star (x : ↥R) (i : Fin (t-1)) : localStar R G s (priv x i) =
    univ.image (fun j : Fin t => (Sum.inl (x,i,j) : Edge R m t)) := by
  classical
  ext e
  rcases e with ⟨y,a,z⟩ | e
  · simp [localStar,atVertex,start,stop,priv,term,eq_comm]
  · simp [localStar,atVertex,start,stop,attach_ne_priv]

theorem terminal_star (x : ↥R) (j : Fin t) : localStar R G s (term x j) =
    insert (.inr (CGMNReplacement.portEdge G s (x.val,j)))
      (univ.image (fun i : Fin (t-1) => (Sum.inl (x,i,j) : Edge R m t))) := by
  classical
  ext e
  rcases e with ⟨y,a,z⟩ | e
  · simp [localStar,atVertex,start,stop,priv,term,eq_comm]
  · simp only [localStar,mem_filter,mem_univ,true_and,atVertex,start,stop,attach_eq_term,
      mem_insert,mem_image,Sum.inl_ne_inr,exists_false,or_false,Sum.inr.injEq]
    constructor
    · rintro (eq | eq)
      · exact (CGMNReplacement.port_first G s e).symm.trans (congrArg (CGMNReplacement.portEdge G s) eq)
      · exact (CGMNReplacement.port_second G s e).symm.trans (congrArg (CGMNReplacement.portEdge G s) eq)
    · rintro rfl
      exact (CGMNReplacement.port_cases G s (x.val,j)).imp Eq.symm Eq.symm

theorem unreplaced_star (x : ↥(Rᶜ)) : localStar R G s (.inr x) =
    (star G x.val).image (fun e => (Sum.inr e : Edge R m t)) := by
  classical
  ext e
  rcases e with ⟨y,a,z⟩ | e
  · simp [localStar,atVertex,start,stop,priv,term]
  · simp [localStar,atVertex,start,stop,attach_eq_unreplaced,BKWCut.star,incident,
      CGMNReplacement.firstPort,CGMNReplacement.secondPort]
    tauto

theorem partial_regular (ht : 0 < t) (v) : (star (graph G s R) v).card = t := by
  classical
  obtain ⟨v,rfl⟩ := (Fintype.equivFin (Vertex R t)).surjective v
  rw [star_card]
  rcases v with ⟨x,i | j⟩ | x
  · rw [show (Sum.inl (x,Sum.inl i) : Vertex R t) = priv x i from rfl, private_star,
      card_image_of_injective _ (fun j k h => congrArg (fun q => q.2.2) (Sum.inl.inj h))]
    simp
  · rw [show (Sum.inl (x,Sum.inr j) : Vertex R t) = term x j from rfl, terminal_star,
      card_insert_of_not_mem (by simp),card_image_of_injective _
      (fun i k h => congrArg (fun q => q.2.1) (Sum.inl.inj h))]
    simp; omega
  · rw [unreplaced_star,card_image_of_injective _ Sum.inr_injective]
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (s x.val)).symm

end MathPapers.Combinatorics.CGMNPartialDegrees
