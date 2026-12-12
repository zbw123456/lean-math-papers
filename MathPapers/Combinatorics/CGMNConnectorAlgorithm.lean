import MathPapers.Combinatorics.CGMNConnectorMass
import MathPapers.Combinatorics.BKWLocalBudgetSearch
import MathPapers.Combinatorics.CGMNSubgraphColoring

/-! Give the full replacement graph executable vertex and edge numbers
and recover the original colour labels of a legal total colouring. -/
namespace MathPapers.Combinatorics.CGMNConnectorAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring CGMNReplacement CGMNBlockTransfer CGMNSubgraphColoring
variable {b m t n d : ℕ} (G : Multi b m) (s : Numbering G t)
variable (v : Vertex b t ≃ Fin n) (k : Edge b m t ≃ Fin d)

def endpoints : Multi n d where
  first := Vector.ofFn fun e => v (start G s (k.symm e))
  second := Vector.ofFn fun e => v (stop G s (k.symm e))
  distinct := by
    intro e eq
    simp only [BKWRegularize.row_get,Equiv.apply_eq_iff_eq] at eq
    have ne := (graph G s).distinct (Fintype.equivFin _ (k.symm e))
    rw [first_edge,second_edge,eq] at ne
    exact ne rfl

noncomputable def inclusion : Embedding (endpoints G s v k) (graph G s) where
  vertex := (v.symm.trans (Fintype.equivFin _)).toEmbedding
  edge := (k.symm.trans (Fintype.equivFin _)).toEmbedding
  first e := by
    change Fintype.equivFin _ (v.symm ((endpoints G s v k).first.get e)) = _
    simp only [endpoints,BKWRegularize.row_get,Equiv.symm_apply_apply]
    exact (first_edge G s (k.symm e)).symm
  second e := by
    change Fintype.equivFin _ (v.symm ((endpoints G s v k).second.get e)) = _
    simp only [endpoints,BKWRegularize.row_get,Equiv.symm_apply_apply]
    exact (second_edge G s (k.symm e)).symm

def connectorCap (t : ℕ) := (t-1)*(t+1)+((t-1)*(t+1))/2+1
def budget (u : Edge b m t) := Sum.elim (fun _ => t+1) (fun _ => connectorCap t) u

theorem numbered (ht : 3≤t) : BKWLocalBudgetSearch.choice (endpoints G s v k) (fun _ => t+2) (budget ∘ k.symm) := by
  intro V E hv he
  let f := inclusion G s v k
  let V' := fill f.vertex V 0
  let E' := fill f.edge E 0
  have on_vertex (x : Vertex b t) : (V'.get (Fintype.equivFin _ x)).toFinset=(V.get (v x)).toFinset := by
    have eq : f.vertex (v x)=Fintype.equivFin _ x := by simp [f,inclusion]
    rw [←eq]; exact congrArg List.toFinset (fill_at f.vertex V 0 (v x))
  have on_edge (e : Edge b m t) : (E'.get (Fintype.equivFin _ e)).toFinset=(E.get (k e)).toFinset := by
    have eq : f.edge (k e)=Fintype.equivFin _ e := by simp [f,inclusion]
    rw [←eq]; exact congrArg List.toFinset (fill_at f.edge E 0 (k e))
  have floors (u : Edge b m t) : budget u≤(edgeList E' u).card := by
    change budget u≤(E'.get (Fintype.equivFin _ u)).toFinset.card
    rw [on_edge]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he (k u)
  obtain ⟨w⟩ := CGMNConnectorMass.large_connectors G s ht (vertexList V') (edgeList E')
    (fun x => by change t+2≤(V'.get (Fintype.equivFin _ x)).toFinset.card; rw [on_vertex]; exact hv (v x)) (fun x i j => floors (.inl (x,i,j))) (fun e => floors (.inr e))
  obtain ⟨z,ok⟩ := CGMNBlockTransfer.to_totalLegal G s V' E' w
  exact ⟨_,by simpa only [V',E',pull_fill] using restrict_legal f ok⟩

def paint {C : Type*} [DecidableEq C] (V : Input n C) (E : Input d C) :=
  BKWPaletteCost.solve (endpoints G s v k) (t+2) (max (t+1) (connectorCap t)) V E

theorem correct {C : Type*} [DecidableEq C] (ht : 3≤t) (V : Input n C) (E : Input d C)
    (hv : ∀ i,t+2≤(V.get i).toFinset.card) (he : ∀ e,budget (k.symm e)≤(E.get e).toFinset.card) :
    ∃ z,(paint G s v k V E).1=some z ∧ totalLegal (endpoints G s v k) V E z := by
  apply BKWLocalBudgetSearch.solve _ (numbered G s v k ht) (fun _ => le_rfl) _ V E hv he
  intro e
  change budget (k.symm e)≤_
  cases k.symm e with
  | inl u => exact le_max_left ..
  | inr u => exact le_max_right ..

theorem cost {C : Type*} [DecidableEq C] (V : Input n C) (E : Input d C) :
    let w := max (t+2) (max (t+1) (connectorCap t))
    (paint G s v k V E).2≤BKWPaletteCost.parameter (n+d) w+(BKWTrimRows.entries V+BKWTrimRows.entries E)*(w+3) :=
  BKWPaletteCost.linear_input ..

end MathPapers.Combinatorics.CGMNConnectorAlgorithm
