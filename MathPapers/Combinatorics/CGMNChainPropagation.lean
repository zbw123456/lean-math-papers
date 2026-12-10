import MathPapers.Combinatorics.CGMNBlockTransfer
import MathPapers.Combinatorics.CGMNBlockPalette

/-! The inverse to the block-colouring construction for the lower bound.
A total colouring on the actual replacement graph restricts to proper
colourings of the complete bipartite blocks. Along a chain whose
internal blocks and connectors have a common palette, its first and
last connector carry the same colour, including the one-edge case. -/
namespace MathPapers.Combinatorics.CGMNChainPropagation

open Finset BKWCut BKWTotalColoring BKWVariableLists
open CGMNReplacement CGMNBlockPalette
variable {b m t : ℕ}

noncomputable abbrev vi (v : Vertex b t) := Fintype.equivFin _ v
noncomputable abbrev ei (e : Edge b m t) := Fintype.equivFin _ e

abbrev internal (x : Fin b) (i : Fin (t-1)) (j : Fin t) : Edge b m t := .inl (x,i,j)
abbrev connector (e : Fin m) : Edge b m t := .inr e

noncomputable def vertexLists (P : Fin b → Finset ℕ) :
    Input (Fintype.card (Vertex b t)) ℕ :=
  Vector.ofFn fun v => (P (((Fintype.equivFin (Vertex b t)).symm v).1)).toList

def edgeList (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) : Edge b m t → Finset ℕ
  | .inl (x,_,_) => P x
  | .inr e => Q e

noncomputable def edgeLists (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) :
    Input (Fintype.card (Edge b m t)) ℕ :=
  Vector.ofFn fun e => (edgeList P Q ((Fintype.equivFin (Edge b m t)).symm e)).toList

theorem vertex_list (P : Fin b → Finset ℕ) (v : Vertex b t) :
    ((vertexLists P).get (vi v)).toFinset = P v.1 := by
  simp only [vertexLists,BKWRegularize.row_get,vi,Equiv.symm_apply_apply,Finset.toList_toFinset]

theorem edge_list (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) (e : Edge b m t) :
    ((edgeLists P Q).get (ei e)).toFinset = edgeList P Q e := by
  simp only [edgeLists,BKWRegularize.row_get,ei,Equiv.symm_apply_apply,Finset.toList_toFinset]

theorem sizes (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) (k : ℕ)
    (hp : ∀ x, (P x).card = k) (hq : ∀ e, (Q e).card = k) :
    (∀ v, (((vertexLists (t := t) P).get v).toFinset).card = k) ∧
    ∀ e, (((edgeLists (t := t) P Q).get e).toFinset).card = k := by
  constructor
  · intro z
    obtain ⟨v,rfl⟩ := (Fintype.equivFin (Vertex b t)).surjective z
    exact (vertex_list P v) ▸ hp v.1
  · intro z
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective z
    rw [show ((edgeLists P Q).get _).toFinset = edgeList P Q e from edge_list ..]
    rcases e with ⟨x,i,j⟩ | e
    · exact hp x
    · exact hq e

structure BlockTrace (G : Multi b m) (s : Numbering G t)
    (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) where
  blocks : ∀ x, Common t (P x)
  connect : Fin m → ℕ
  listed : ∀ e, connect e ∈ Q e
  fits : ∀ p : Port b t, compatible (blocks p.1) p.2 (connect (portEdge G s p))

theorem read_total (G : Multi b m) (s : Numbering G t) (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ)
    (paint) (ok : totalLegal (graph G s) (vertexLists P) (edgeLists P Q) paint) :
    Nonempty (BlockTrace G s P Q) := by
  obtain ⟨z⟩ := CGMNBlockTransfer.from_totalLegal G s _ _ ok
  have vl : CGMNBlockTransfer.vertexList (vertexLists (t := t) P) = (fun v => P v.1) :=
    funext (vertex_list P)
  have el : CGMNBlockTransfer.edgeList (edgeLists (t := t) P Q) = edgeList P Q :=
    funext (edge_list P Q)
  rw [vl,el] at z
  refine ⟨⟨CGMNBlockTransfer.localBlock G s _ _ z,
    fun k => z.w (connector k),fun k => z.wm (connector k),?_⟩⟩
  intro p
  let e := connector (b := b) (t := t) (portEdge G s p)
  have inc := (CGMNBlockTransfer.terminal_incidence G s p e).mpr (Or.inr rfl)
  refine ⟨z.incident (term p) e inc,fun i eq => ?_⟩
  exact Sum.noConfusion (z.star (term p) e (internal p.1 i p.2) inc (Or.inr rfl) eq)

variable {G : Multi b m} {s : Numbering G t} {P : Fin b → Finset ℕ} {Q : Fin m → Finset ℕ}

def allowed (T : BlockTrace G s P Q) (x : Fin b) (c : ℕ) :=
  ∃ j, compatible (T.blocks x) j c

def step (T : BlockTrace G s P Q) (L : Finset ℕ) (x y : Fin b) :=
  ∃ c ∈ L, allowed T x c ∧ allowed T y c

theorem edge_step (T : BlockTrace G s P Q) (e : Fin m) :
    step T (Q e) (G.first.get e) (G.second.get e) := by
  refine ⟨T.connect e,T.listed e,⟨(firstPort G s e).2,?_⟩,⟨(secondPort G s e).2,?_⟩⟩
  · simpa only [port_first] using T.fits (firstPort G s e)
  · simpa only [port_second] using T.fits (secondPort G s e)

theorem chain_ends (T : BlockTrace G s P Q) (ht : 3 ≤ t) (L : Finset ℕ) (size : L.card = t+1)
    (x y : Fin b) (inside : List (Fin b))
    (chain : List.Chain' (step T L) (x :: (inside ++ [y])))
    (common : ∀ z ∈ inside, P z = L) : step T L x y := by
  induction inside generalizing x with
  | nil => exact List.chain'_pair.mp chain
  | cons z rest ih =>
    obtain ⟨c,mc,fx,j,fit⟩ := (List.chain'_cons.mp chain).1
    obtain ⟨d,md,⟨k,other⟩,fy⟩ := ih z (List.chain'_cons.mp chain).2 (fun a ha => common a (List.mem_cons_of_mem _ ha))
    have same := common z (List.mem_cons_self ..)
    have card : (P z).card = t+1 := same ▸ size
    obtain ⟨_,ℓ,_,used,_⟩ := CGMNBlockPalette.lemma_4 t ht _ card (T.blocks z)
    have cℓ := (corollary_5 t ht _ card _ used j c fit).2 (same ▸ mc)
    have dℓ := (corollary_5 t ht _ card _ used k d other).2 (same ▸ md)
    exact ⟨c,mc,fx,(cℓ.trans dℓ.symm) ▸ fy⟩

end MathPapers.Combinatorics.CGMNChainPropagation
