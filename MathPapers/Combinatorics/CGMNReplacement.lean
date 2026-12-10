import MathPapers.Combinatorics.CompleteTotalLists
import MathPapers.Combinatorics.BKWSevenChoice

/-! The terminal ports and edge set of R_t(G) (arXiv:2611.37707v1, p. 2).
Each original edge is one connector. Incidences at a block are numbered by
a bijection with Fin t, as in the definition in the paper. -/
namespace MathPapers.Combinatorics.CGMNReplacement

open BKWCut BKWVariableLists BKWTotalColoring CompleteTotalLists
open Finset
variable {b m t : ℕ}

abbrev Port (b t : ℕ) := Fin b × Fin t
abbrev Vertex (b t : ℕ) := Fin b × (Fin (t-1) ⊕ Fin t)
abbrev Edge (b m t : ℕ) := (Fin b × Fin (t-1) × Fin t) ⊕ Fin m

abbrev Numbering (G : Multi b m) (t : ℕ) := ∀ i, Fin t ≃ ↥(star G i)

noncomputable def number (G : Multi b m) (h : ∀ i, (star G i).card = t) : Numbering G t :=
  fun i => (Fintype.equivFinOfCardEq (by simpa using h i)).symm

variable (G : Multi b m) (s : Numbering G t)

def portEdge (p : Port b t) : Fin m := (s p.1 p.2).val

def firstPort (e : Fin m) : Port b t :=
  (G.first.get e, (s _).symm ⟨e,mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩)

def secondPort (e : Fin m) : Port b t :=
  (G.second.get e, (s _).symm ⟨e,mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩)

theorem port_first (e : Fin m) : portEdge G s (firstPort G s e) = e := by
  simp [portEdge,firstPort]

theorem port_second (e : Fin m) : portEdge G s (secondPort G s e) = e := by
  simp [portEdge,secondPort]

theorem ports_differ (e : Fin m) : firstPort G s e ≠ secondPort G s e :=
  fun eq => G.distinct e (congrArg Prod.fst eq)

theorem port_ext {p q : Port b t} (hx : p.1 = q.1)
    (he : portEdge G s p = portEdge G s q) : p = q := by
  rcases p with ⟨x,j⟩
  rcases q with ⟨y,k⟩
  change x = y at hx
  subst y
  exact Prod.ext rfl ((s x).injective (Subtype.ext he))

theorem port_cases (p : Port b t) :
    p = firstPort G s (portEdge G s p) ∨ p = secondPort G s (portEdge G s p) := by
  rcases (mem_filter.mp (s p.1 p.2).property).2 with h | h
  · exact Or.inl (port_ext G s h (port_first G s _).symm)
  · exact Or.inr (port_ext G s h (port_second G s _).symm)

def mate (p : Port b t) : Port b t :=
  if p = firstPort G s (portEdge G s p) then secondPort G s (portEdge G s p)
  else firstPort G s (portEdge G s p)

theorem mate_first (e) : mate G s (firstPort G s e) = secondPort G s e := by
  simp [mate,port_first]

theorem mate_second (e) : mate G s (secondPort G s e) = firstPort G s e := by
  simp [mate,port_second,(ports_differ G s e).symm]

theorem mate_involution : Function.Involutive (mate G s) := by
  intro p
  rcases port_cases G s p with h | h <;> conv_lhs => rw [h]
  · rw [mate_first,mate_second]; exact h.symm
  · rw [mate_second,mate_first]; exact h.symm

theorem mate_cross (p : Port b t) : (mate G s p).1 ≠ p.1 := by
  rcases port_cases G s p with h | h
  · let e := portEdge G s p
    have eq : p = firstPort G s e := h
    rw [eq,mate_first]
    exact (G.distinct _).symm
  · let e := portEdge G s p
    have eq : p = secondPort G s e := h
    rw [eq,mate_second]
    exact G.distinct _

theorem mate_edge (p : Port b t) : portEdge G s (mate G s p) = portEdge G s p := by
  let e := portEdge G s p
  rcases port_cases G s p with h | h
  · have eq : p = firstPort G s e := h
    rw [eq,mate_first,port_first,port_second]
  · have eq : p = secondPort G s e := h
    rw [eq,mate_second,port_second,port_first]

abbrev priv (x : Fin b) (i : Fin (t-1)) : Vertex b t := (x,.inl i)
abbrev term (p : Port b t) : Vertex b t := (p.1,.inr p.2)

def start : Edge b m t → Vertex b t
  | .inl (x,i,_) => priv x i
  | .inr e => term (firstPort G s e)

def stop : Edge b m t → Vertex b t
  | .inl (x,_,j) => term (x,j)
  | .inr e => term (secondPort G s e)

noncomputable def graph :
    Multi (Fintype.card (Vertex b t)) (Fintype.card (Edge b m t)) where
  first := Vector.ofFn fun e => Fintype.equivFin _ (start G s ((Fintype.equivFin _).symm e))
  second := Vector.ofFn fun e => Fintype.equivFin _ (stop G s ((Fintype.equivFin _).symm e))
  distinct := by
    intro e eq
    simp only [BKWRegularize.row_get,Equiv.apply_eq_iff_eq] at eq
    cases h : (Fintype.equivFin (Edge b m t)).symm e with
    | inl a => rw [h] at eq; exact Sum.noConfusion (congrArg Prod.snd eq)
    | inr k => rw [h] at eq; exact G.distinct k (congrArg Prod.fst eq)

theorem first_edge (e : Edge b m t) :
    (graph G s).first.get (Fintype.equivFin _ e) = Fintype.equivFin _ (start G s e) := by
  simp only [graph,BKWRegularize.row_get,Equiv.symm_apply_apply]

theorem second_edge (e : Edge b m t) :
    (graph G s).second.get (Fintype.equivFin _ e) = Fintype.equivFin _ (stop G s e) := by
  simp only [graph,BKWRegularize.row_get,Equiv.symm_apply_apply]

end MathPapers.Combinatorics.CGMNReplacement
