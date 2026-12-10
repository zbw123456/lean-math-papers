import MathPapers.Combinatorics.CGMNReplacement
import MathPapers.Combinatorics.BKWSevenCycles

/-! The vertices and edges of R_t(G) are encoded by rows. Even when the
base has parallel edges, two connectors cannot share a port, and only
internal edges meet a private vertex. Thus the replacement is simple. -/
namespace MathPapers.Combinatorics.CGMNReplacementSimple

open Finset BKWCut CGMNReplacement
variable {b m t : ℕ}

theorem terminal_inj {p q : Port b t} (eq : term p = term q) : p = q :=
  Prod.ext (congrArg (fun z : Vertex b t => z.1) eq)
    (Sum.inr.inj (congrArg (fun z : Vertex b t => z.2) eq))

theorem endpoint_injective (G : Multi b m) (s : Numbering G t) :
    Function.Injective (fun e => s(start G s e,stop G s e)) := by
  rintro (⟨x,i,j⟩ | e) (⟨y,k,l⟩ | f) eq
  · rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,_⟩
    · have xx := congrArg Prod.fst a
      have ii := Sum.inl.inj (congrArg Prod.snd a)
      have jj := Sum.inr.inj (congrArg Prod.snd b)
      exact congrArg Sum.inl (Prod.ext xx (Prod.ext ii jj))
    · exact Sum.noConfusion (congrArg Prod.snd a)
  · rcases Sym2.eq_iff.mp eq with ⟨a,_⟩ | ⟨a,_⟩ <;> exact Sum.noConfusion (congrArg Prod.snd a)
  · rcases Sym2.eq_iff.mp eq with ⟨a,_⟩ | ⟨_,a⟩ <;> exact Sum.noConfusion (congrArg Prod.snd a)
  · apply congrArg Sum.inr
    rcases Sym2.eq_iff.mp eq with ⟨a,_⟩ | ⟨a,_⟩
    · simpa only [port_first] using congrArg (portEdge G s) (terminal_inj a)
    · simpa only [port_first,port_second] using congrArg (portEdge G s) (terminal_inj a)

theorem row_injective (G : Multi b m) (s : Numbering G t) :
    Function.Injective (BKWSevenCycles.key (graph G s)) := by
  intro e f eq
  obtain ⟨i,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective e
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective f
  apply congrArg (Fintype.equivFin (Edge b m t))
  apply endpoint_injective G s
  simpa only [BKWSevenCycles.key,first_edge,second_edge,Sym2.eq_iff,Equiv.apply_eq_iff_eq] using eq

theorem key_of_incident {G : Multi b m} {x e} (h : incident G x e) :
    BKWSevenCycles.key G e = s(x,BKWSevenState.opposite G x e) := by
  rcases h with rfl | rfl
  · simp [BKWSevenCycles.key,BKWSevenState.opposite]
  · simp [BKWSevenCycles.key,BKWSevenState.opposite,G.distinct,Sym2.eq_swap]

theorem replacement_simple (G : Multi b m) (s : Numbering G t) : BKWSevenSurface.simple (graph G s) := by
  intro x e he f hf eq
  apply row_injective G s
  exact (key_of_incident (mem_filter.mp he).2).trans
    ((congrArg (fun y => s(x,y)) eq).trans (key_of_incident (mem_filter.mp hf).2).symm)

end MathPapers.Combinatorics.CGMNReplacementSimple
