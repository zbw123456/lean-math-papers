import MathPapers.Combinatorics.CGMNReplacement

/-! CGMN, Section 5, p. 9. Each replaced base vertex becomes a complete
bipartite block. The other base vertices survive as single vertices; every
base edge joins the two selected ports or the corresponding singletons. -/
namespace MathPapers.Combinatorics.CGMNPartialReplacement

open Finset BKWCut
variable {b m t : ℕ}

abbrev Vertex (R : Finset (Fin b)) (t : ℕ) := (↥R × (Fin (t-1) ⊕ Fin t)) ⊕ ↥(Rᶜ)
abbrev Edge (R : Finset (Fin b)) (m t : ℕ) := (↥R × Fin (t-1) × Fin t) ⊕ Fin m

def owner {R : Finset (Fin b)} : Vertex R t → Fin b
  | .inl (x,_) => x
  | .inr x => x

abbrev priv {R : Finset (Fin b)} (x : ↥R) (i : Fin (t-1)) : Vertex R t := .inl (x,.inl i)
abbrev term {R : Finset (Fin b)} (x : ↥R) (j : Fin t) : Vertex R t := .inl (x,.inr j)

def attach (R : Finset (Fin b)) (p : CGMNReplacement.Port b t) : Vertex R t :=
  if h : p.1 ∈ R then term ⟨p.1,h⟩ p.2 else .inr ⟨p.1,mem_compl.mpr h⟩

@[simp] theorem owner_attach (R : Finset (Fin b)) (p : CGMNReplacement.Port b t) :
    owner (attach R p) = p.1 := by unfold attach; split <;> rfl

variable (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def start : Edge R m t → Vertex R t
  | .inl (x,i,_) => priv x i
  | .inr e => attach R (CGMNReplacement.firstPort G s e)

def stop : Edge R m t → Vertex R t
  | .inl (x,_,j) => term x j
  | .inr e => attach R (CGMNReplacement.secondPort G s e)

noncomputable def graph :
    Multi (Fintype.card (Vertex R t)) (Fintype.card (Edge R m t)) where
  first := Vector.ofFn fun e => Fintype.equivFin _ (start G s R ((Fintype.equivFin _).symm e))
  second := Vector.ofFn fun e => Fintype.equivFin _ (stop G s R ((Fintype.equivFin _).symm e))
  distinct := by
    intro e eq
    simp only [BKWRegularize.row_get,Equiv.apply_eq_iff_eq] at eq
    cases he : (Fintype.equivFin (Edge R m t)).symm e with
    | inl a => rw [he] at eq; exact Sum.noConfusion (congrArg Prod.snd (Sum.inl.inj eq))
    | inr k =>
      rw [he] at eq
      have bad := congrArg owner eq
      exact G.distinct k (by simpa only [start,stop,owner_attach] using bad)

theorem first_edge (e : Edge R m t) :
    (graph G s R).first.get (Fintype.equivFin _ e) = Fintype.equivFin _ (start G s R e) := by
  simp only [graph,BKWRegularize.row_get,Equiv.symm_apply_apply]

theorem second_edge (e : Edge R m t) :
    (graph G s R).second.get (Fintype.equivFin _ e) = Fintype.equivFin _ (stop G s R e) := by
  simp only [graph,BKWRegularize.row_get,Equiv.symm_apply_apply]

def atVertex (v : Vertex R t) (e : Edge R m t) := start G s R e = v ∨ stop G s R e = v

theorem connector_incidence (p : CGMNReplacement.Port b t) :
    atVertex G s R (attach R p) (.inr (CGMNReplacement.portEdge G s p)) :=
  (CGMNReplacement.port_cases G s p).imp (fun h => congrArg (attach R) h.symm) (fun h => congrArg (attach R) h.symm)

theorem port_of_incident (x : Fin b) (e : Fin m) (h : incident G x e) :
    ∃ j : Fin t, CGMNReplacement.portEdge G s (x,j) = e := by
  let a : ↥(star G x) := ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨(s x).symm a,congrArg Subtype.val ((s x).apply_symm_apply a)⟩

end MathPapers.Combinatorics.CGMNPartialReplacement
